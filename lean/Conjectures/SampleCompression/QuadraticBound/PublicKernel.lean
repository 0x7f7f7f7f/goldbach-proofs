import Conjectures.SampleCompression.QuadraticBound.PublicReturn

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Finset Real RecordCount History Finish Potential
open scoped Classical

variable {S X A B : Type} {s : S} {d N : ℕ} {C L t m : ℝ}

structure Ledger (S X A B : Type) (s : S) (d : ℕ) (C L : ℝ) where
  next : S → Letter A B → S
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

structure Trial (e : Ledger S X A B s d C L) (t m : ℝ) (N : ℕ) (x : S) where
  Ω : Type
  [finite : Fintype Ω]
  law : Law Ω
  send : Ω → Letter A B
  raw : Ω → X → ℝ
  value : Ω → ℝ
  moment : Bound law.prob (fun w z => raw w z - e.test x z)
    (fun w => variance C d L m / 2 * (e.clock (e.next x (send w)) - e.clock x))
    (gamma d L)
  means : ∀ a z, (∑ w with send w = a, law.prob w * raw w z) =
    ∑ w with send w = a, law.prob w * e.test (e.next x a) z
  reset : ∀ a, (∑ w with send w = a, law.prob w * value w) ≤
    ∑ w with send w = a, law.prob w * e.potential (e.next x a)
  drift : (∑ w, law.prob w * (e.potential x - value w)) ≤
    ∑ w, law.prob w * (used (send w) * fee C d L t N)
  failure : (∑ w, if e.failed x (send w) then law.prob w else 0) ≤ 1/(d:ℝ)^6
  check : ∀ w, 0 < law.prob w → Slot C d L (t^290) (t^880) m (send w)
    (e.clock (e.next x (send w)) - e.clock x) (e.H (e.next x (send w)) - e.H x)
    (e.added x (send w)) (e.last (e.next x (send w)) - e.last x)

namespace Trial

instance {e : Ledger S X A B s d C L} {x : S} (a : Trial e t m N x) : Fintype a.Ω := a.finite
variable {e : Ledger S X A B s d C L} {x : S} (a : Trial e t m N x)
variable [Fintype A] [Fintype B]

def publicLaw : Law (Letter A B) := SurvivorSet.observe a.law a.send

theorem push (f : Letter A B → ℝ) :
    (∑ u, a.publicLaw.prob u * f u) = ∑ w, a.law.prob w * f (a.send w) :=
  push_sum a.law.prob a.send f

theorem support (u : Letter A B) (hu : 0 < a.publicLaw.prob u) :
    ∃ w, a.send w = u ∧ 0 < a.law.prob w := by
  change 0 < ∑ w, cut a.law.prob a.send u w at hu
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
  by_cases he : a.send w = u
  · exact ⟨w,he,(a.law.nonneg w).lt_of_ne (Ne.symm (by simpa [cut,he] using hw))⟩
  · exact False.elim (hw (by simp [cut,he]))

theorem projected :
    Bound a.publicLaw.prob (fun u z => e.test (e.next x u) z - e.test x z)
      (fun u => variance C d L m / 2 * (e.clock (e.next x u) - e.clock x))
      (gamma d L) := by
  apply a.moment.project (signal := a.send)
  refine ⟨fun f => (a.push f).symm, ?_, fun _ => rfl⟩
  intro f z
  rw [← sum_fiberwise univ a.send]
  refine sum_eq_zero fun u _ => ?_
  calc
    _ = (∑ w with a.send w = u, (a.law.prob w * a.raw w z -
        a.law.prob w * e.test (e.next x u) z)) * f u := by
      rw [sum_mul]
      refine sum_congr rfl fun w hw => ?_
      simp only [(mem_filter.mp hw).2]
      ring
    _ = 0 := by rw [sum_sub_distrib, a.means, sub_self, zero_mul]

theorem public_drift :
    (∑ u, a.publicLaw.prob u * (e.potential x - e.potential (e.next x u))) ≤
      ∑ u, a.publicLaw.prob u * (used u * fee C d L t N) := by
  have h : (∑ w, a.law.prob w * a.value w) ≤
      ∑ w, a.law.prob w * e.potential (e.next x (a.send w)) := by
    rw [← sum_fiberwise univ a.send, ← sum_fiberwise univ a.send
      (fun w => a.law.prob w * e.potential (e.next x (a.send w)))]
    refine sum_le_sum fun u _ => (a.reset u).trans_eq ?_
    exact sum_congr rfl fun w hw => by simp only [(mem_filter.mp hw).2]
  rw [a.push (fun u => e.potential x - e.potential (e.next x u)),
      a.push (fun u => used u * fee C d L t N)]
  apply le_trans _ a.drift
  simp only [mul_sub,sum_sub_distrib]
  exact sub_le_sub_left h _

theorem public_failure :
    (∑ u, if e.failed x u then a.publicLaw.prob u else 0) ≤ 1/(d:ℝ)^6 := by
  have h := a.push (fun u => if e.failed x u then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  exact h.trans_le a.failure

variable (family : ∀ x : S, Trial e t m N x)

def kernel : Kernel S A B where
  prob x := (family x).publicLaw.prob
  nonneg x := (family x).publicLaw.nonneg
  total x := (family x).publicLaw.total
  next := e.next

def process : TreeProcess (kernel family) s X d C L t m N where
  clock := e.clock
  H := e.H
  last := e.last
  test := e.test
  potential := e.potential
  failed := e.failed
  added := e.added
  time := e.time
  trace := e.trace
  last_le := e.last_le
  check x u hu := by
    obtain ⟨w,rfl,hw⟩ := (family x).support u hu
    exact (family x).check w hw
  moment x := (family x).projected
  drift x := (family x).public_drift
  failure x := (family x).public_failure

end Trial

end SampleCompression.PublicTree
end
