import Conjectures.SampleCompression.QuadraticBound.PublicTree

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Real Finset RecordCount History Finish Finish.Conditional
open scoped Classical

variable {S A B X : Type*} [Fintype A] [Fintype B] {n d : ℕ} {C L t m N R : ℝ}

namespace Kernel
variable {K : Kernel S A B} {s : S}

lemma transfer (j : Fin n) (u : Word A B n) (g h : S → Letter A B → ℝ)
    (local_le : ∀ x, (∑ a, K.prob x a * g x a) ≤ ∑ a, K.prob x a * h x a) :
    (∑ w : K.Leaf s n, given p (before j) u w * g (state w j.val) (w.val j)) ≤
    ∑ w : K.Leaf s n, given p (before j) u w * h (state w j.val) (w.val j) := by
  apply sub_nonpos.mp
  have he := compare (K := K) (s := s) j u (fun x a => g x a - h x a) (fun x => by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_nonpos.mpr (local_le x))
  simpa only [mul_sub,sum_sub_distrib] using he

lemma prefix_moment (j : Fin n) (u : Word A B n)
    (hu : 0 < mass (p (K := K) (s := s)) (before j) u)
    (D : S → Letter A B → X → ℝ) (v : S → Letter A B → ℝ) (γ : ℝ)
    (local_bound : ∀ x, Bound (K.prob x) (D x) (v x) γ) :
    Bound (given (p (K := K) (s := s)) (before j) u)
      (fun w => D (state w j.val) (w.val j)) (fun w => v (state w j.val) (w.val j)) γ := by
  refine ⟨fun w => ?_,prefix_total j u hu,fun z => ?_⟩
  · unfold given
    split
    · exact (div_pos w.property hu).le
    · exact le_rfl
  · have he := transfer (K := K) (s := s) j u
      (fun x a => exp (γ * D x a z - γ^2*v x a)) (fun _ _ => 1) (fun x => by
        simp only [mul_one, K.total]
        exact (local_bound x).mgf z)
    simpa only [mul_one,prefix_total j u hu] using he

theorem invariant (w : K.Leaf s n) (P : S → Prop)
    (first : P s) (step : ∀ x a, 0 < K.prob x a → P x → P (K.next x a))
    (j : ℕ) (hj : j ≤ n) : P (state w j) := by
  induction j with
  | zero => exact first
  | succ j ih =>
    rw [state, K.advance s w.val ⟨j,hj⟩]
    exact step _ _ (positive w ⟨j,hj⟩) (ih (Nat.le_of_succ_le hj))

theorem supermartingale (K : Kernel S A B) (s : S) (V : S → ℝ)
    (step : ∀ x, ∑ a, K.prob x a * V (K.next x a) ≤ V x)
    (n : ℕ) : (∑ w : K.Leaf s n, p w * V (state w n)) ≤ V s := by
  rw [show (∑ w : K.Leaf s n, p w * V (state w n)) =
      ∑ w : Word A B n, K.weight s w * V (K.run s w n) from
    K.support_sum s (fun w => V (K.run s w n))]
  suffices ∀ j, j ≤ n → (∑ w : Word A B n, K.weight s w * V (K.run s w j)) ≤ V s
    from this _ le_rfl
  intro j
  induction j with
  | zero => intro; simp only [begin_run, ← sum_mul,K.weight_total,one_mul,le_refl]
  | succ j ih =>
    intro hj
    apply le_trans _ (ih (Nat.le_of_succ_le hj))
    let i : Fin n := ⟨j,hj⟩
    have he := K.resample s i (fun _ => 1) (fun x a => V (K.next x a))
    simp only [one_mul, ← K.advance] at he
    change (∑ w, K.weight s w * V (K.run s w (i.val+1))) ≤ _
    rw [he]
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (step _) (K.weight_nonneg s w)

end Kernel

open Kernel

structure TreeProcess (K : Kernel S A B) (s : S) (X : Type*) (d : ℕ) (C L t m N : ℝ) where
  clock : S → ℝ
  H : S → ℝ
  last : S → ℝ
  test : S → X → ℝ
  potential : S → ℝ
  failed : S → Letter A B → Bool
  added : S → Letter A B → ℕ
  time : ∀ x, clock x - clock s ≤ 2
  trace : ∀ x, H x - H s ≤ C*d*L
  last_le : ∀ x, last x - last s ≤ 1
  check : ∀ x a, 0 < K.prob x a → Slot C d L (t^290) (t^880) m a
    (clock (K.next x a) - clock x) (H (K.next x a) - H x) (added x a)
    (last (K.next x a) - last x)
  moment : ∀ x, Bound (K.prob x) (fun a z => test (K.next x a) z - test x z)
    (fun a => variance C d L m / 2 * (clock (K.next x a) - clock x)) (gamma d L)
  drift : ∀ x, (∑ a, K.prob x a * (potential x - potential (K.next x a))) ≤
    ∑ a, K.prob x a * (used a * fee C d L t N)
  failure : ∀ x, (∑ a, if failed x a then K.prob x a else 0) ≤ 1/(d:ℝ)^6

namespace TreeProcess

variable {K : Kernel S A B} {s : S} (r : TreeProcess K s X d C L t m N)

def account (w : K.Leaf s n) : Account C d L (t^290) (t^880) m w.val where
  clock j := r.clock (state w j)
  H j := r.H (state w j)
  added j := r.added (state w j.val) (w.val j)
  last j := r.last (state w (j.val+1)) - r.last (state w j.val)
  check j := by
    simp only [state, K.advance]
    exact r.check _ _ (positive w j)
  time := r.time _
  trace := r.trace _
  final_slot := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => r.last (state w (j+1)) - r.last (state w j)), sum_range_sub
        (fun j => r.last (state w j))]
    exact r.last_le _

def steps : Steps (K.Leaf s (d^3)) A B X d C L t m N where
  p := p
  nonneg w := w.property.le
  total := K.p_total _ _
  record w := w.val
  distinct := Subtype.val_injective
  path := r.account
  failed w j := r.failed (state w j.val) (w.val j)
  potential w j := r.potential (state w j)
  score j w z := r.test (state w j) z - r.test s z
  start w z := sub_self _
  same j w v e := by
    have hx : state w j.val = state v j.val := K.same s j e
    simp only [account, hx]
    exact ⟨True.intro, rfl⟩
  compare j := by
    intro f u hu
    have hm := prefix_moment (K := K) (s := s) j u hu
      (fun x a z => r.test (K.next x a) z - r.test x z)
      (fun x a => variance C d L m / 2 * (r.clock (K.next x a) - r.clock x))
      (gamma d L) r.moment
    have hd := transfer (K := K) (s := s) j u
      (fun x a => r.potential x - r.potential (K.next x a))
      (fun _ a => used a * fee C d L t N) r.drift
    have hf := transfer (K := K) (s := s) j u
      (fun x a => if r.failed x a then 1 else 0)
      (fun _ _ => 1/(d:ℝ)^6) (fun x => by
        simp only [mul_ite, mul_one, mul_zero, ← sum_mul, K.total, one_mul]
        exact r.failure x)
    refine ⟨?_,?_,?_⟩
    · simp only [account,state,K.advance,sub_sub_sub_cancel_right]
      exact hm
    · simp only [state,K.advance]
      exact hd
    · simp only [mul_ite,mul_one,mul_zero,← sum_mul,prefix_total j u hu,one_mul] at hf
      exact hf

include r in

theorem stopped (h : Scale C d L t R m N)
    (done : S → Prop)
    (idle : ∀ x, 0 < K.prob x none → done (K.next x none))
    (stays : ∀ x a, 0 < K.prob x a → done x → done (K.next x a))
    (w : K.Leaf s (d^3)) : done (state w (d^3)) := by
  by_contra hbad
  have reach (i : ℕ) (hi : i ≤ d^3) (good : done (state w i)) :
      done (state w (d^3)) := by
    suffices ∀ j : ℕ, i ≤ j → j ≤ d^3 → done (state w j) from this _ hi le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro; exact good
    | succ j _ ih =>
      intro hj
      rw [state,K.advance s w.val ⟨j,hj⟩]
      exact stays _ _ (positive w ⟨j,hj⟩) (ih (Nat.le_of_succ_le hj))
  have all (j : Fin (d^3)) : used (w.val j) = 1 := by
    cases he : w.val j with
    | some => rfl
    | none =>
      have hp := positive w j
      rw [he] at hp
      apply False.elim
      apply hbad
      apply reach (j.val+1) j.isLt
      rw [state,K.advance,he]
      exact idle _ hp
  have bound := h.below_cap (r.account w)
  simp only [segments,all,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_pow] at bound
  exact lt_irrefl _ bound

theorem width (size : S → ℕ) (first : size s = 0)
    (inc : ∀ x a, 0 < K.prob x a → size (K.next x a) ≤ size x + r.added x a)
    (w : K.Leaf s (d^3)) :
    size (state w (d^3)) ≤ ∑ j, (r.steps.path w).added j := by
  let f := fun j => (size (state w j) : ℝ)
  have step (j : Fin (d^3)) : f (j.val+1) - f j.val ≤ ((r.steps.path w).added j : ℝ) := by
    unfold f
    rw [sub_le_iff_le_add',state,K.advance]
    exact_mod_cast inc _ _ (positive w j)
  have h := sum_le_sum (s := univ) (fun j _ => step j)
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j),sum_range_sub,
      ← Nat.cast_sum] at h
  have hz : f 0 = 0 := by simp [f,state,first]
  rw [hz,sub_zero] at h
  exact Nat.cast_le.mp h

theorem success (ok : S → Prop) (first : ok s)
    (good : ∀ x a, 0 < K.prob x a → ok x → r.failed x a = false → ok (K.next x a))
    (w : K.Leaf s (d^3)) (hw : ∀ j, r.steps.failed w j = false) :
    ok (state w (d^3)) := by
  suffices ∀ j, j ≤ d^3 → ok (state w j) from this _ le_rfl
  intro j
  induction j with
  | zero => intro; exact first
  | succ j ih =>
    intro hj
    rw [state,K.advance s w.val ⟨j,hj⟩]
    exact good _ _ (positive w ⟨j,hj⟩) (ih (Nat.le_of_succ_le hj)) (hw ⟨j,hj⟩)

end TreeProcess

end SampleCompression.PublicTree
end
