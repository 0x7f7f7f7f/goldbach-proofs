import Conjectures.SampleCompression.QuadraticBound.Modes
import Conjectures.SampleCompression.QuadraticBound.Hit

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Forced

open Finset SampleCompression.Modes SampleCompression.Score
open SampleCompression.Contraction SampleCompression.Hit

variable {A I X : Type*} [DecidableEq A] [DecidableEq I]
variable (g : A → I) (r : A → ℝ)

section Law

variable [Fintype A] [Fintype I]

def law : Law (Finset A) :=
  ⟨prob g r, prob_nonneg g r, prob_total g r⟩

theorem margin (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) (a : A) :
    avg (law g r) (fun w => bit (active w a)) = r a := by
  simpa [avg, law, bit, mul_ite] using
    marginal g r a (hr a).1 ((hr a).2.trans (by norm_num))

theorem pair_volume (a b : A) (hne : a ≠ b) :
    avg (law g r) (fun w => bit (active w a) * bit (active w b)) =
      volume g r {a,b} ∅ := by
  let s := ((univ : Finset A).erase a).erase b
  have ha : a ∉ s := by simp [s]
  have hb : b ∉ s := notMem_erase _ _
  have ins : insert b s = univ.erase a :=
    insert_erase (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
  have he : (insert a (insert b s)).powerset = univ := by
    rw [ins, insert_erase (mem_univ _)]
    ext; simp
  have ha' : a ∉ insert b s := by simp [hne, ha]
  unfold avg
  rw [← he, sum_insert _ _ _ ha', sum_insert _ _ _ hb]
  calc
    _ = ∑ w ∈ s.powerset, volume g r (w ∪ {a,b}) ((s \ w) ∪ ∅) := by
      apply sum_congr rfl
      intro w hw
      have hwa : a ∉ w := notMem_of_mem_powerset_of_notMem hw ha
      have hwb : b ∉ w := notMem_of_mem_powerset_of_notMem hw hb
      have comp : univ \ insert a (insert b w) = s \ w := by
        ext c
        simp [s, and_assoc, and_comm]
      have yes : w ∪ {a,b} = insert a (insert b w) := by
        rw [union_comm, insert_union, singleton_union]
      simp [law, prob, bit, active, hwa, hwb, hne, hne.symm, comp, yes]
    _ = volume g r {a,b} ∅ := partition g r _ _ _
      (by
        intro c hc
        have hc' := mem_erase.mp hc
        simp [hc'.1, (mem_erase.mp hc'.2).1])
      (by simp)

theorem pair (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (a b : A) (hne : g a ≠ g b) :
    avg (law g r) (fun w => bit (active w a) * bit (active w b)) = r a * r b := by
  have h1 (c : A) : r c ≤ 1 := (hr c).2.trans (by norm_num)
  have first : interval g r {a,b} ∅ (g a) = r a := by
    simp [interval, hi, lo, filter_insert, filter_singleton, hne.symm,
      min_eq_left (h1 a), max_eq_right (hr a).1]
  have second : interval g r {a,b} ∅ (g b) = r b := by
    simp [interval, hi, lo, filter_insert, filter_singleton, hne,
      min_eq_left (h1 b), max_eq_right (hr b).1]
  have rest (i : I) (hi' : i ∈ univ.erase (g b)) (h : i ≠ g a) :
      interval g r {a,b} ∅ i = 1 := by
    simp [interval, hi, lo, filter_insert, filter_singleton, h.symm, (mem_erase.mp hi').1.symm]
  rw [pair_volume g r a b (fun e => hne (congrArg g e)), volume,
    ← prod_erase_mul _ _ (mem_univ (g b)),
    prod_eq_single (g a) rest (by simp [hne]), first, second]

theorem mem_of_le {w : Finset A} (hw : 0 < prob g r w)
    {a b : A} (same : g a = g b) (le : r a ≤ r b) (ha : a ∈ w) : b ∈ w := by
  by_contra hb
  have hyes : hi g r w (g a) ≤ r a :=
    (fold_min_le _).mpr (Or.inr ⟨a, mem_filter.mpr ⟨ha, rfl⟩, le_rfl⟩)
  have hno : r b ≤ lo g r (univ \ w) (g a) :=
    (le_fold_max _).mpr (Or.inr ⟨b,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hb⟩, same.symm⟩, le_rfl⟩)
  have zero : interval g r w (univ \ w) (g a) = 0 :=
    max_eq_left (sub_nonpos.mpr (hyes.trans (le.trans hno)))
  exact hw.ne' (prod_eq_zero (mem_univ (g a)) zero)

theorem active_eq {w : Finset A} (hw : 0 < prob g r w)
    {a b : A} (same : g a = g b) (eq : r a = r b) :
    active w a = active w b := by
  have iff : a ∈ w ↔ b ∈ w :=
    ⟨mem_of_le g r hw same eq.le, mem_of_le g r hw same.symm eq.ge⟩
  simp only [active, iff]

end Law

variable (l : I → ℝ)

def extra (w : Finset A) (i : I) : Bool :=
  decide (∃ a ∈ w, g a = i ∧ r a = l i)

omit [DecidableEq A] in
theorem extra_iff (w : Finset A) (i : I) :
    extra g r l w i = true ↔ ∃ a ∈ w, g a = i ∧ r a = l i := by
  simp [extra]

section Cost

variable [Fintype A] [Fintype I]

theorem extra_eq {a : A} {i : I} (hai : g a = i) (ha : r a = l i)
    {w : Finset A} (hw : 0 < prob g r w) :
    extra g r l w i = active w a := by
  apply Bool.eq_iff_iff.mpr
  rw [extra_iff, active, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, hbi, hr⟩
    exact mem_of_le g r hw (hbi.trans hai.symm) (hr.trans ha.symm).le hb
  · exact fun h => ⟨a,h,hai,ha⟩

theorem extra_prob (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hl : ∀ i, 0 ≤ l i) (i : I) :
    avg (law g r) (fun w => bit (extra g r l w i)) ≤ l i := by
  by_cases h : ∃ a, g a = i ∧ r a = l i
  · obtain ⟨a, hai, ha⟩ := h
    refine le_of_eq (Eq.trans ?_ ((margin g r hr a).trans ha))
    apply sum_congr rfl
    intro w _
    rcases (prob_nonneg g r w).eq_or_lt with hz | hp
    · simp [law, ← hz]
    · simp only [extra_eq g r l hai ha hp]
  · have none (w : Finset A) : extra g r l w i = false := by
      apply decide_eq_false
      rintro ⟨a, _, hi, hrate⟩
      exact h ⟨a, hi, hrate⟩
    simp only [none, show bit false = 0 by rfl, avg_const]
    exact hl i

end Cost

variable [Fintype I] [DecidableEq X] (test : I → X)

def F (w : Finset A) : Finset X :=
  (univ.filter fun i => extra g r l w i).image test

theorem mem_F {a : A} {w : Finset A} (bottom : r a = l (g a))
    (on : active w a = true) : test (g a) ∈ F g r l test w := by
  apply mem_image.mpr
  refine ⟨g a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  exact (extra_iff g r l w (g a)).mpr ⟨a, of_decide_eq_true on, rfl, bottom⟩

theorem force {E : A → Finset X} (hits : ∀ a, test (g a) ∈ E a)
    {a : A} {w : Finset A} (bottom : r a = l (g a)) (on : active w a = true) :
    ∃ x ∈ E a, x ∈ F g r l test w :=
  ⟨test (g a), hits a, mem_F g r l test bottom on⟩

variable [Fintype A]

theorem expected_card (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hl : ∀ i, 0 ≤ l i) :
    avg (law g r) (fun w => ((F g r l test w).card : ℝ)) ≤ ∑ i, l i := by
  have h (w : Finset A) : ((F g r l test w).card : ℝ) ≤ ∑ i, bit (extra g r l w i) := by
    simp only [F, bit, sum_boole]
    exact Nat.cast_le.mpr card_image_le
  refine (avg_le_avg (law g r) h).trans ?_
  rw [avg_sum]
  exact sum_le_sum fun i _ => extra_prob g r l hr hl i

end SampleCompression.Forced
end
