import Conjectures.SampleCompression.QuadraticBound.Return
import Conjectures.SampleCompression.QuadraticBound.TeachingCost
import Conjectures.SampleCompression.QuadraticBound.FinishBudget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Return

open Finset Real SampleCompression.MenuSeed SampleCompression.Compactness
open SampleCompression.Reduction SampleCompression.Potential
open SampleCompression.Prefix SampleCompression.RootEdges
open SampleCompression.Teaching SampleCompression.Teaching.Encoding
open SampleCompression.Teaching.TraceEntropy
open SampleCompression.Teaching.Prediction
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {d n m M k N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    {R C : ℝ}

def loss (C : ℝ) (d : ℕ) (R : ℝ) := 50 * C^2 * d * log (exp 1 * R)

def coefficient (C : ℝ) := ⌈2204 + 1000*C + 50*C^2⌉₊

def Outcome (S : Sample X) (q : Law ↥H) (z : Rows q → Z) (Y : Rows q → Mask N)
    (d n m : ℕ) (C R : ℝ) : Prop :=
  ∃ (p : Law (Rows q)) (E : Finset ↥S) (L : Mask N),
    push p.prob z = push (source q).prob z ∧
    (∀ x : ↥S, |expectation p x - expectation (source q) x| ≤ 1 / logD d ^ 2) ∧
    (E.card : ℝ) ≤ 2 * C^2 * m ∧
    width L ≤ survivors N m n ∧
    TraceEntropy.cond (source q) z Y - loss C d R ≤
      TraceEntropy.cond p z (fun h => (old q E h, RootEdges.read Y L h))

theorem info_nonnegative {I A B : Type} [Fintype I] [DecidableEq A] [DecidableEq B]
    (p : Law I) (a : I → A) (b : I → B) : 0 ≤ TraceEntropy.cond p a b := by
  rw [← info_sum]
  exact sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (info_nonneg _ _ _ _)

theorem scheme_width {P U : Finset ↥S} {A : Positive.Design}
    (s : Scheme A (table q U) (old q P) m M k) (i : Rows q) :
    width ((binary ∘ s.virtual) i) ≤ k * (8*A.d) := by
  rw [Function.comp_apply, binary_width]
  exact s.sparse_tests i

theorem scheme_info {P U : Finset ↥S} {A : Positive.Design}
    (s : Scheme A (table q U) (old q P) m M k) :
    TraceEntropy.cond (source q) s.augmented (binary ∘ s.virtual) ≤
      (model H S).condH q P U := by
  rw [binary_info, ← table_entropy, s.initial_recovery]
  exact le_add_of_nonneg_left (add_nonneg (info_nonnegative _ _ _) (info_nonnegative _ _ _))

theorem coefficient_one (hc : 0 ≤ C) : 1 ≤ coefficient C := by
  have h : 1 ≤ (coefficient C : ℝ) :=
    le_trans (by linarith only [hc,sq_nonneg C]) (Nat.le_ceil _)
  exact_mod_cast h

theorem size_fit {r : ℕ} (hc : 0 ≤ C) (h : (r:ℝ) ≤ 2*C^2*m) :
    (2*1100 + 4)*m + r ≤ coefficient C * m := by
  have he : 2204 + 2*C^2 ≤ (coefficient C : ℝ) :=
    le_trans (by linarith only [hc,sq_nonneg C]) (Nat.le_ceil _)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith only [h, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]

theorem log_one (hR : 1 ≤ R) : 1 ≤ log (exp 1 * R) := by
  rw [log_mul (exp_pos _).ne' (zero_lt_one.trans_le hR).ne', log_exp]
  exact le_add_of_nonneg_right (log_nonneg hR)

theorem cost_fit (hR : 1 ≤ R) (h : teachingLoss d n m R ≤ 1000*C*d*log (exp 1*R)) :
    teachingLoss d n m R + loss C d R ≤ penalty (coefficient C) d R := by
  have he : 1000*C + 50*C^2 ≤ (coefficient C : ℝ) :=
    le_trans (by linarith) (Nat.le_ceil _)
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) d))
    (zero_le_one.trans (log_one hR))
  unfold penalty loss
  linarith only [hz,h]

theorem reduce_table {P U : Finset ↥S}
    (hv : Menu.VCAtMost H d) (hd : 0 < d) (hR : 1 ≤ R) (hc : 0 ≤ C)
    (cap : (model H S).condH q P U ≤ d * R)
    (hm : 0 < m) (hn : m ≤ U.card) (hM : 0 < M) (hcap : 2*M ≤ U.card)
    (near : U.card ≤ M*m)
    (hash : (3 * (8*(d:ℝ)) / M)^1100 * U.card ≤ 1)
    (cost : teachingLoss d U.card m R ≤ 1000*C*d*log (exp 1*R))
    (walk : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (z : Rows q → Z)
      (Y : Rows q → Mask (1100*M)), VC Y (8800*d) →
      (∀ i, width (Y i) ≤ 8800*d) →
      TraceEntropy.cond (source q) z Y ≤ d * R →
      Outcome S q z Y d U.card m C R) :
    Short P U q (coefficient C * m) (penalty (coefficient C) d R) (1 / logD d ^ 2) := by
  have hH := (table_entropy q P U).le.trans cap
  obtain ⟨s, code, _⟩ := finite_teaching (source q) (old q P) (table q U) hd
    (table_vc q U hv) hR hH hm hn hM hcap hash
  have sparse (i : Rows q) : width ((binary ∘ s.virtual) i) ≤ 8800*d := by
    have h := scheme_width s i
    change width ((binary ∘ s.virtual) i) ≤ 1100*(8*d) at h
    exact h.trans_eq (by ring)
  obtain ⟨p,E,L,eq,drift,perm,alive,ent⟩ :=
    walk _ s.augmented (binary ∘ s.virtual) (vc_sparse _ sparse) sparse
      ((scheme_info s).trans cap)
  have short := from_scheme s hM (hm.trans_le hn) near code eq drift
    (le_refl E.card) alive ent
  exact short.mono (size_fit hc perm) (cost_fit hR cost)

end SampleCompression.Return
end
