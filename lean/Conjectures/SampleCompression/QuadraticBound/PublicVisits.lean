import Conjectures.SampleCompression.QuadraticBound.PublicKernel

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Finset Real RecordCount Finish Potential SurvivorSet
open scoped Classical

variable {S X A B Ω : Type} [Fintype Ω] {s : S} {d N k : ℕ} {C L t : ℝ}

inductive Visits (d : ℕ) (ok : Ω → Prop) (rem : Ω → ℕ) (out : Ω → Fin N → ℝ) :
    ℕ → (Fin N → ℝ) → Law Ω → Prop where
  | leaf {k r p} (spec : ∀ w, 0 < p.prob w → ok w → rem w = k ∧ out w = r) :
      Visits d ok rem out k r p
  | extra {k r p} {J : Type} [Fintype J] (μ : Law J) (branch : J → Law Ω)
      (valid : ∀ j, Visits d ok rem out k r (branch j))
      (mix : ∀ w, p.prob w = ∑ j, μ.prob j * (branch j).prob w) :
      Visits d ok rem out k r p
  | visit {k r p} (plus minus : Fin N → Law Ω)
      (up : ∀ i, Visits d ok rem out k (advance d r i true) (plus i))
      (down : ∀ i, Visits d ok rem out k (advance d r i false) (minus i))
      (mix : ∀ w, p.prob w = ∑ i, (N : ℝ)⁻¹ * (((plus i).prob w + (minus i).prob w) / 2)) :
      Visits d ok rem out (k+1) r p

theorem Visits.resume {ok : Ω → Prop} {rem : Ω → ℕ} {out : Ω → Fin N → ℝ}
    {r : Fin N → ℝ} {p : Law Ω} (v : Visits d ok rem out k r p) (b : ℝ) :
    ∑ w, p.prob w * risk d b ok rem out w ≤ bound d b k r := by
  induction v with
  | @leaf k r p h =>
    calc
      _ ≤ ∑ w, p.prob w * bound d b k r := by
        apply sum_le_sum
        intro w _
        rcases (p.nonneg w).eq_or_lt with he | hp
        · simp [← he]
        apply mul_le_mul_of_nonneg_left _ hp.le
        unfold risk
        split
        · rename_i hw
          rw [(h w hp hw).1,(h w hp hw).2]
        · exact bound_nonneg _ _ _ _
      _ = _ := by rw [← sum_mul,p.total,one_mul]
  | @extra k r p J _ μ branch _ mix ih =>
    calc
      _ = ∑ j, μ.prob j * ∑ w, (branch j).prob w * risk d b ok rem out w := by
        simp only [mix,sum_mul,mul_sum,mul_assoc]
        rw [sum_comm]
      _ ≤ ∑ j, μ.prob j * bound d b k r :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (μ.nonneg j)
      _ = _ := by rw [← sum_mul,μ.total,one_mul]
  | @visit k r p plus minus _ _ mix up down =>
    rw [bound_step]
    calc
      _ = ∑ i, (N : ℝ)⁻¹ * (((∑ w, (plus i).prob w * risk d b ok rem out w) +
          (∑ w, (minus i).prob w * risk d b ok rem out w))/2) := by
        simp only [mix,div_eq_mul_inv,sum_mul,← sum_add_distrib,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_add (up i) (down i)) (by norm_num)) (by positivity)

namespace Trial

variable [Fintype A] [Fintype B] {m : ℕ}
    {e : Ledger S X A B s d C L} (family : ∀ x : S, Trial e t m N x)

structure Restart (b : ℝ) where
  ok : S → Prop
  rem : S → ℕ
  rate : S → Fin N → ℝ
  init : ok s
  clock : rem s = 2*N*d^40
  rates : rate s = start N b
  good : ∀ x a, 0 < (family x).publicLaw.prob a → ok x → e.failed x a = false →
    ok (e.next x a)
  idle : ∀ x, 0 < (family x).publicLaw.prob none → ok (e.next x none) →
    rem (e.next x none) = 0
  stays : ∀ x a, 0 < (family x).publicLaw.prob a → (ok x → rem x = 0) →
    ok (e.next x a) → rem (e.next x a) = 0
  absorb : ∀ x a, 0 < (family x).publicLaw.prob a → ¬ok x → ¬ok (e.next x a)
  sampling : ∀ x, ok x → let child := fun w => e.next x ((family x).send w)
    Visits d (ok ∘ child) (rem ∘ child) (rate ∘ child) (rem x) (rate x) (family x).law

namespace Restart
variable {family} {b : ℝ} (a : Restart family b)

theorem compare (x : S) :
    (∑ u, (family x).publicLaw.prob u * risk d b a.ok a.rem a.rate (e.next x u)) ≤
      risk d b a.ok a.rem a.rate x := by
  by_cases h : a.ok x
  · rw [(family x).push (fun u => risk d b a.ok a.rem a.rate (e.next x u))]
    conv_rhs => rw [risk,ite_eq_left h]
    exact (a.sampling x h).resume b
  · conv_rhs => rw [risk,ite_eq_right h]
    apply sum_nonpos
    intro u _
    rcases ((family x).publicLaw.nonneg u).eq_or_lt with he | hp
    · rw [← he,zero_mul]
    · rw [risk,ite_eq_right (a.absorb x u hp h),mul_zero]

def stream : Stream (process family) b where
  ok := a.ok
  rem := a.rem
  rate := a.rate
  init := a.init
  clock := a.clock
  rates := a.rates
  good := a.good
  idle := a.idle
  stays := a.stays
  compare := a.compare

end Restart
end Trial

end SampleCompression.PublicTree
end
