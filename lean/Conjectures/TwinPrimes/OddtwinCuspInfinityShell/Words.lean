import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.OneStep

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {I : Type} [Fintype I]

def word (k : ℕ) (v : Fin k → K) : Arr K[X] :=
  ⟨1,CGU.PP k 1 v,0,X^k⟩

lemma word_det (k : ℕ) (v : Fin k → K) :
    (word k v).det = X^k := by simp [word,Arr.det]

lemma word_empty (v : Fin 0 → K) : word 0 v = 1 := by
  apply Arr.ext <;> simp [word,CGU.PP]

lemma word_cons (k : ℕ) (x : K) (v : Fin k → K) :
    word (k+1) (Fin.cons x v) = digit x * word k v := by
  have he : CGU.PP (k+1) 1 (Fin.cons x v) = C x*X^k + CGU.PP k 1 v := by
    rw [CGU.PP,Fin.sum_univ_succ,CGU.PP]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,one_mul,
      Fin.val_succ]
    refine congrArg (C x*X^k + ·) (sum_congr rfl fun i _ => ?_)
    rw [show k-(i.val+1)=k-1-i by omega]
  apply Arr.ext <;> simp [digit,word,he,pow_succ',add_comm]

theorem iterate_atom (k : ℕ) (f : Frame K) :
    ∃ g : (Fin k → K) → Frame K, (∀ v, (g v).mat = f.mat * word k v) ∧
      (∑ v, atom π (g v)) = (rootQ K:ℂ)^k • run π (atom π f) k := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun _ => f, fun v => by simp [word_empty], ?_⟩
    rw [Fintype.sum_unique,pow_zero,one_smul,run_zero]
  | succ k ih =>
    obtain ⟨a,ha,hstep⟩ := digit_step π f
    choose g hg hh using fun x => ih (a x)
    let e := Fin.consEquiv (fun _ : Fin (k+1) => K)
    let h := fun v : Fin (k+1) → K => g (e.symm v).1 (e.symm v).2
    have he (x : K) (v : Fin k → K) : h (e (x,v)) = g x v := by
      simp only [h,e.symm_apply_apply]
    refine ⟨h,?_,?_⟩
    · intro v
      obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
      rw [he,hg,ha,mul_assoc,show e (x,y) = Fin.cons x y from rfl,word_cons]
    · rw [← Equiv.sum_comp e (fun v => atom π (h v)), Fintype.sum_prod_type]
      simp only [he,hh,run]
      rw [← smul_sum, ← map_sum, hstep, map_smul,smul_smul,pow_succ,pow_succ,
        Module.End.mul_apply]

def family (f : I → Frame K) (k : ℕ) (a : I × (Fin k → K)) :=
  (f a.1).mat * word k a.2

lemma iterate_packet (k : ℕ) (f : I → Frame K) (z : I → ℂ) :
    ∃ g : I × (Fin k → K) → Frame K, (∀ a, (g a).mat = family f k a) ∧
      packet π g (fun a => z a.1) = (rootQ K:ℂ)^k • run π (packet π f z) k := by
  choose g hg he using fun i => iterate_atom π k (f i)
  refine ⟨fun a => g a.1 a.2, fun a => hg _ _, ?_⟩
  rw [packet,Fintype.sum_prod_type,run,packet,map_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← smul_sum,he,run,map_smul,smul_comm]

lemma E_smul (A : Profile K R) (r : ℂ) (M : ℕ) : E (r • A) M = ‖r‖^2 * E A M := by
  simp only [E,eo,ei,Pi.smul_apply,norm_smul,mul_pow,← mul_sum,mul_add]

lemma E_scale (A : Profile K R) (k M : ℕ) :
    E ((rootQ K:ℂ)^k • A) M = (q K)^k * E A M := by
  rw [E_smul, norm_pow,Complex.norm_real, Real.norm_of_nonneg (rootQ_pos K).le,
    ← pow_mul, Nat.mul_comm k 2, pow_mul, rootQ,Real.sq_sqrt (q_pos K).le]

end Shell
