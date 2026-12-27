import Conjectures.SampleCompression.QuadraticBound.PublicReset
import Conjectures.SampleCompression.QuadraticBound.PublicKernel
import Conjectures.SampleCompression.QuadraticBound.ReturnSteps

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ObservedReset

open Finset Real Potential Compactness Teaching.TraceEntropy
open Prefix (Mask)
open Return (Rows source source_pos signed old column expectation)
open Coupling PublicReset
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H]
    {q : Law ↥H} {S : Sample X} {Z : Type} [Fintype Z] [DecidableEq Z]
    {W U : Type} [Fintype W] [Fintype U] {N : ℕ}

def test (q : Law ↥H) (a : ↥S × Bool) (h : Rows q) : ℝ :=
  if column q a.1 h = a.2 then 1 else 0

theorem score_test (p : Law (Rows q)) (a : ↥S × Bool) :
    score (test q) p a =
      if a.2 then expectation p a.1 else 1 - expectation p a.1 := by
  cases a with
  | mk x b =>
    cases b
    · change score (test q) p (x,false) = 1 - expectation p x
      apply eq_sub_of_add_eq
      rw [score, expectation, ← sum_add_distrib]
      refine Eq.trans ?_ p.total
      exact sum_congr rfl fun h _ => by cases hx : column q x h <;> simp [test,hx]
    · change score (test q) p (x,true) = expectation p x
      exact sum_congr rfl fun h _ => by cases hx : column q x h <;> simp [test,hx]

theorem increment_eq (p r : Law (Rows q)) :
    increment (test (S := S) q) p r = fun a => signed r a - signed p a := by
  funext a
  rw [increment,score_test,score_test]
  cases hb : a.2 <;> simp [signed,hb]

theorem signed_score (p : Law (Rows q)) (a : ↥S × Bool) :
    signed p a = score (test q) p a - score (test q) (source q) a := by
  have h := congrFun (increment_eq (S := S) (source q) p) a
  simpa [increment,signed] using h.symm

theorem old_more {E F : Finset ↥S} (h : E ⊆ F) :
    determines (old q F) (old q E) := by
  intro i j eq
  exact (Return.old_iff E i j).mpr fun x hx => (Return.old_iff F i j).mp eq x (h hx)

def valOf (p : Law (Rows q)) (z : Rows q → Z) (Y : Rows q → Mask N)
    (E : Finset ↥S) {r : Fin N → ℝ} (ok : ∀ i, 0 < r i ∧ r i < 1) :=
  GlobalPotential.value p (source q) (GibbsBudget.product r ok) z (old q E) Y

theorem reset (p : Law W) (s : W → U) (Q : W → Law (Rows q)) (P : Law (Rows q))
    (z : Rows q → Z) (Y : Rows q → Mask N) (E : Finset ↥S) (F : U → Finset ↥S)
    (pos : ∀ w h, 0 < (Q w).prob h)
    (same : ∀ w, push (Q w).prob z = push P.prob z) (more : ∀ u, E ⊆ F u)
    {r : U → Fin N → ℝ} (ok : ∀ u i, 0 < r u i ∧ r u i < 1) (v : U → ℝ) (γ : ℝ)
    (mg : History.Bound p.prob
      (fun w a => signed (S := S) (Q w) a - signed P a) (v ∘ s) γ) :
    (∀ u h, 0 < (posterior p s Q u).prob h) ∧
    (∀ u, push (posterior p s Q u).prob z = push P.prob z) ∧
    History.Bound (observed p s).prob
      (fun u a => signed (S := S) (posterior p s Q u) a - signed P a) v γ ∧
    avg p (fun w => valOf (Q w) z Y E (ok (s w))) ≤
      avg (observed p s) (fun u => valOf (posterior p s Q u) z Y (F u) (ok u)) := by
  have m : History.Bound p.prob (fun w => increment (test (S := S) q) P (Q w)) (v ∘ s) γ :=
    by simpa only [increment_eq] using mg
  obtain ⟨fixed,projected,gain⟩ := PublicReset.reset p s Q P (source q) pos source_pos z
    (old q E) (fun u => old q (F u)) Y (fun u => old_more (more u)) same
    (fun u => GibbsBudget.product _ (ok u)) (fun u => GibbsBudget.product_pos (ok u))
    (test (S := S) q) v γ m
  exact ⟨PublicReset.positive p s pos,fixed,by simpa only [increment_eq] using projected,gain⟩

omit [Fintype U] in
theorem fiber (p : Law W) (s : W → U) (u : U) (f : W → ℝ) :
    (∑ w with s w = u, p.prob w * f w) = push p.prob s u * avg (given p s u) f := by
  rw [sum_filter,avg,mul_sum]
  exact sum_congr rfl fun w _ => by
    rw [← mul_assoc,given_weight,cut,ite_mul,zero_mul]

omit [Fintype U] in
theorem constant_fiber (p : Law W) (s : W → U) (u : U) (c : ℝ) :
    (∑ w with s w = u, p.prob w * c) = push p.prob s u * c := by
  rw [fiber,avg_const]

omit [Fintype U] in
theorem fiber_mean (p : Law W) (s : W → U) (Q : W → Law (Rows q)) (u : U)
    (a : ↥S × Bool) :
    (∑ w with s w = u, p.prob w * signed (Q w) a) =
      push p.prob s u * signed (posterior p s Q u) a := by
  rw [fiber]
  congr 1
  simp only [signed_score,avg,mul_sub,sum_sub_distrib,← sum_mul, Law.total,one_mul]
  exact congrArg (fun y => y - score (test q) (source q) a)
    (PublicReset.linear (given p s u) Q (test q) a)

omit [Fintype U] in
theorem fiber_gain (p : Law W) (s : W → U) (Q : W → Law (Rows q)) (P : Law (Rows q))
    (z : Rows q → Z) (Y : Rows q → Mask N) (E F : Finset ↥S) (u : U)
    (pos : ∀ w h, 0 < (Q w).prob h)
    (same : ∀ w, push (Q w).prob z = push P.prob z)
    (more : 0 < push p.prob s u → E ⊆ F)
    {r : Fin N → ℝ} (ok : ∀ i, 0 < r i ∧ r i < 1) :
    (∑ w with s w = u, p.prob w * valOf (Q w) z Y E ok) ≤
      push p.prob s u * valOf (posterior p s Q u) z Y F ok := by
  rw [fiber]
  rcases (Prices.push_nonneg p.nonneg s u).eq_or_lt with hu | hu
  · rw [← hu,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (GlobalPotential.merge (PublicReset.positive p s pos u) source_pos
      (GibbsBudget.product_pos ok) z (old q E) (old q F) Y (old_more (more hu))
      (given p s u) Q (fun _ => rfl) (fun i _ =>
        (same i).trans (PublicReset.marginal p s z same u).symm)) hu.le

omit [Fintype U] [Fintype Z] in

theorem fiber_invariant (p : Law W) (s : W → U) (Q : W → Law (Rows q))
    (P : Law (Rows q)) (z : Rows q → Z) (E : Finset ↥S) (F : U → Finset ↥S)
    (r : U → Fin N → ℝ)
    (pos : ∀ w h, 0 < (Q w).prob h)
    (same : ∀ w, push (Q w).prob z = push P.prob z)
    (append : ∀ w, 0 < p.prob w → E ⊆ F (s w))
    (interior : ∀ w, 0 < p.prob w → ∀ i, 0 < r (s w) i ∧ r (s w) i < 1)
    (u : U) (hu : 0 < push p.prob s u) :
    (∀ h, 0 < (posterior p s Q u).prob h) ∧
    push (posterior p s Q u).prob z = push P.prob z ∧
    E ⊆ F u ∧ determines (old q (F u)) (old q E) ∧
    ∃ ok : ∀ i, 0 < r u i ∧ r u i < 1,
      ∀ mask, 0 < (GibbsBudget.product (r u) ok).prob mask := by
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
  have eq : s w = u := by
    by_contra h
    exact hw (ite_eq_right h)
  have hp : 0 < p.prob w := (p.nonneg w).lt_of_ne
    (Ne.symm (by simpa only [cut,eq,if_true] using hw))
  subst u
  exact ⟨PublicReset.positive p s pos _,PublicReset.marginal p s z same _,
    append w hp,old_more (append w hp),interior w hp,GibbsBudget.product_pos _⟩

end SampleCompression.ObservedReset
end
