import Conjectures.SampleCompression.QuadraticBound.Transcript

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.QueryBatch

open Finset Real SampleCompression.Potential SampleCompression.Query
  SampleCompression.Teaching.TraceEntropy SampleCompression.Cross SampleCompression.Transcript
open scoped Classical

structure Frontier (A X : Type*) where
  f : A → Finset A
  act : Finset A → Bool
  E : List X

variable {A Z X : Type*} [Fintype A] [DecidableEq A] [DecidableEq Z]
  {p q : Law A} {z : A → Z} {read : X → A → Bool} {a b θ : ℝ}
  {r s t : Frontier A X}

def first (z : A → Z) (X : Type*) : Frontier A X where
  f := canonical z
  act := fun _ => true
  E := []

def halt (s : Frontier A X) : Frontier A X := { s with act := fun _ => false }

def entropy (p : Law A) (z : A → Z) (s : Frontier A X) :=
  Teaching.TraceEntropy.cond p z s.f

def gains (p : Law A) (read : X → A → Bool) (s : Frontier A X) (x : X) :=
  gain p s.f s.act (read x)

structure Valid (p : Law A) (z : A → Z) (read : X → A → Bool)
    (a b θ : ℝ) (s : Frontier A X) : Prop where
  cert : Certificate p z read s.f s.E a b θ
  ok : eligible p z s.f b s.act

lemma initial [Fintype Z] (hp : positive p) (ha : 0 ≤ a) (hb : 0 < b) :
    Valid p z read a b θ (first z X) := by
  refine ⟨(Transcript.start hp ha hb.le).canon,?_⟩
  intro i _
  change info p z (canonical z) i < b
  rw [canonical_info,parent_info p hp (show determines z z from fun _ _ h => h),sub_self]
  exact hb

lemma stop (h : Valid p z read a b θ s) : Valid p z read a b θ (halt s) :=
  ⟨h.cert,fun _ hi => by simp [halt] at hi⟩

def next (p : Law A) (z : A → Z) (read : X → A → Bool) (b : ℝ)
    (s : Frontier A X) (x : X) : Frontier A X :=
  let f := canonical (Query.split s.f s.act (read x))
  { f := f
    act := fun j => decide (∃ i, f i = j ∧ s.act (s.f i) = true ∧ info p z f i < b)
    E := x :: s.E }

lemma refines (p : Law A) (z : A → Z) (read : X → A → Bool)
    (b : ℝ) (s : Frontier A X) (x : X) :
    determines (next p z read b s x).f s.f :=
  fun i j h => congrArg Prod.fst ((same_label (Query.split s.f s.act (read x)) i j).mp h)

lemma live (hp : positive p) (h : Valid p z read a b θ s) (x : X) (i : A) :
    let t := next p z read b s x
    t.act (t.f i) = true ↔ s.act (s.f i) = true ∧ info p z t.f i < b := by
  let t := next p z read b s x
  change decide (∃ j, t.f j = t.f i ∧ s.act (s.f j) = true ∧ info p z t.f j < b) = true ↔ _
  rw [decide_eq_true_eq]
  refine ⟨?_,fun hi => ⟨i,rfl,hi⟩⟩
  rintro ⟨j,hj,h₁,h₂⟩
  have he := refines p z read b s x j i hj
  have hz := h.cert.parents j i he
  have hf : determines t.f z := fun u v e => h.cert.parents u v (refines p z read b s x u v e)
  rw [he] at h₁
  rw [parent_info p hp hf,hj,hz,← parent_info p hp hf] at h₂
  exact ⟨h₁,h₂⟩

lemma advance (hp : positive p) (h : Valid p z read a b θ s)
    (low : entropy p z s < a) {x : X} (hg : θ ≤ gains p read s x) :
    Valid p z read a b θ (next p z read b s x) :=
  ⟨(h.cert.query hp h.ok low hg).canon,fun i hi => ((live hp h x i).mp hi).2⟩

def First (rank : X → ℕ) (p : Law A) (read : X → A → Bool)
    (θ : ℝ) (s : Frontier A X) (x : X) : Prop :=
  θ ≤ gains p read s x ∧ ∀ y, θ ≤ gains p read s y → rank x ≤ rank y

lemma choose (rank : X → ℕ) (h : ∃ x, θ ≤ gains p read s x) :
    ∃ x, First rank p read θ s x := by
  have he : ∃ k, ∃ x, θ ≤ gains p read s x ∧ rank x = k := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hr⟩ := Nat.find_spec he
  exact ⟨x,hx,fun y hy => hr.trans_le (Nat.find_min' he ⟨y,hy,rfl⟩)⟩

inductive Batch (rank : X → ℕ) (p : Law A) (z : A → Z) (read : X → A → Bool)
    (a b θ : ℝ) : Frontier A X → Frontier A X → Prop
  | early {s : Frontier A X} (high : a ≤ entropy p z s) : Batch rank p z read a b θ s (halt s)
  | quiet {s : Frontier A X} (low : entropy p z s < a)
      (none : ∀ x, gains p read s x < θ) : Batch rank p z read a b θ s s
  | query {s t : Frontier A X} {x : X} (low : entropy p z s < a) (pick : First rank p read θ s x)
      (rest : Batch rank p z read a b θ (next p z read b s x) t) :
      Batch rank p z read a b θ s t

variable {rank : X → ℕ}

theorem terminate (rank : X → ℕ) (hp : positive p) (ht : 0 < θ)
    (h : Valid p z read a b θ s) :
    ∃ t, Batch rank p z read a b θ s t := by
  suffices aux : ∀ k, ⌊(a + log 2) / θ⌋₊ < s.E.length + k →
      ∃ t, Batch rank p z read a b θ s t by
    exact aux (⌊(a + log 2) / θ⌋₊ + 1) (by omega)
  intro k
  induction k generalizing s with
  | zero =>
    intro hk
    have hn := h.cert.length ht
    omega
  | succ k ih =>
    intro hk
    rcases le_or_gt a (entropy p z s) with high|low
    · exact ⟨_,.early high⟩
    by_cases hg : ∃ x, θ ≤ gains p read s x
    · obtain ⟨x,hx⟩ := choose rank hg
      have hv := advance hp h low hx.1
      obtain ⟨t,hb⟩ := ih hv (by simp only [next,List.length_cons]; omega)
      exact ⟨t,.query low hx hb⟩
    · push Not at hg
      exact ⟨_,.quiet low hg⟩

theorem Batch.valid (run : Batch rank p z read a b θ s t)
    (hp : positive p) (h : Valid p z read a b θ s) : Valid p z read a b θ t := by
  induction run with
  | early => exact stop h
  | quiet => exact h
  | query low pick _ ih => exact ih (advance hp h low pick.1)

theorem Batch.criterion (run : Batch rank p z read a b θ s t) :
    (a ≤ entropy p z t ∧ ∀ j, t.act j = false) ∨
      (entropy p z t < a ∧ ∀ x, gains p read t x < θ) := by
  induction run with
  | early high => exact .inl ⟨high,fun _ => rfl⟩
  | quiet low none => exact .inr ⟨low,none⟩
  | query _ _ _ ih => exact ih

theorem Batch.quiet_end (run : Batch rank p z read a b θ s t)
    (ht : 0 < θ) (x : X) : gains p read t x < θ := by
  rcases run.criterion with ⟨_,he⟩|⟨_,hl⟩
  · rw [gains,gain_eq]
    simp [he,ht]
  · exact hl x

theorem Batch.refine (run : Batch rank p z read a b θ s t) : determines t.f s.f := by
  induction run with
  | early => exact fun _ _ he => he
  | quiet => exact fun _ _ he => he
  | query _ _ _ ih => exact fun i j he => refines _ _ _ _ _ _ i j (ih _ _ he)

theorem Batch.no_return (run : Batch rank p z read a b θ s t)
    (hp : positive p) (h : Valid p z read a b θ s) (i : A) :
    t.act (t.f i) = true → s.act (s.f i) = true := by
  induction run with
  | early => simp [halt]
  | quiet => exact id
  | query low pick _ ih =>
    exact fun hi => ((live hp h _ i).mp (ih (advance hp h low pick.1) hi)).1

theorem Batch.protection (run : Batch rank p z read a b θ s t)
    (hp : positive p) (h : Valid p z read a b θ s) (low : entropy p z t < a)
    (i : A) (hi : info p z t.f i < b) (ha : s.act (s.f i) = true) :
    t.act (t.f i) = true := by
  induction run with
  | early high => exact False.elim (high.not_gt low)
  | quiet => exact ha
  | @query s t x hs pick rest ih =>
    have h' := advance hp h hs pick.1
    have he := log_le_log (push_pos p.nonneg t.f (hp i))
      (fiber_mono p _ _ rest.refine i)
    have hc : info p z (next p z read b s x).f i < b := by
      rw [parent_info p hp (rest.valid hp h').cert.parents] at hi
      rw [parent_info p hp h'.cert.parents]
      linarith only [hi,he]
    exact ih h' low hi ((live hp h x i).mpr ⟨ha,hc⟩)

end SampleCompression.QueryBatch
end
