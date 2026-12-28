import Conjectures.TriangleLogSaving.Rv01.CLowFactors

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc PrimeRows Real
open scoped Classical
variable {c : Case} (e : Setup c)

lemma atom_core (x : Point c) (s : ℝ) (l k : ℕ) :
    e.atom e.core x s l k = (e.β l:ℂ)^k *
      cis (e.theta x l k - (e.center+s)*((k:ℝ)*Real.log l)) := by
  rw [atom,core,mul_assoc,← cis_add,theta,phase]
  congr 2
  ring

lemma unit_factor (f : ℕ → ℕ → ℂ) (x : Point c) (s : ℝ)
    {l : ℕ} (hf : ∀ k, f l k = unitTerm k) : e.factor f x s l = 1 := by
  rw [factor,sum_eq_single (0:Fin (depth c+1))]
  · simp [atom,hf,unitTerm,cis_zero]
  · intro k _ hk
    have h : k.val ≠ 0 := fun he => hk (Fin.ext he)
    simp [atom,hf,unitTerm,h]
  simp

lemma note_factor (x : Point c) (s : ℝ) {l : ℕ} (hl : l ≤ c.Q) :
    e.factor e.core x s l =
      (Many.note l (depth c) (e.theta x)).val ((e.center+s)*Real.log l) := by
  refine sum_congr rfl fun k _ => ?_
  have h : l ≠ c.p := ne_of_lt (lt_of_le_of_lt hl e.legal.next)
  rw [e.atom_core,Many.note_term,β,ite_eq_right h,Many.decay,
    Complex.ofReal_inv,inv_pow,div_eq_mul_inv,mul_comm]

lemma main_split (x : Point c) (s : ℝ) :
    (e.main.full x).val s = (e.remote.full x).val s *
      (Many.choir c.Q (depth c) (e.theta x)).val (e.center+s) := by
  have h : P c.Q ⊆ P c.p := by
    intro l hl
    obtain ⟨hp,hu⟩ := mem_prime.mp hl
    exact mem_prime.mpr ⟨hp,hu.trans e.legal.next.le⟩
  rw [main,remote,e.val_tape,e.val_tape,Many.choir_prod,
    prod_coe_sort (P c.Q) (fun l => (Many.note l (depth c) (e.theta x)).val
      ((e.center+s)*Real.log l)),
    ← prod_sdiff (f:=e.factor e.core x s) h,← prod_sdiff (f:=e.factor e.high x s) h]
  have h1 : ∏ l ∈ P c.Q, e.factor e.high x s l = 1 := by
    apply prod_eq_one
    intro l hl
    exact e.unit_factor e.high x s (fun k => by simp [high,(mem_prime.mp hl).2])
  rw [h1,mul_one]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun l hl => ?_
    obtain ⟨hp,hu⟩ := mem_sdiff.mp hl
    have h2 : ¬l ≤ c.Q := fun hh => hu (mem_prime.mpr ⟨(mem_prime.mp hp).1,hh⟩)
    simp [factor,atom,high,h2]
  exact prod_congr rfl fun l hl => e.note_factor x s (mem_prime.mp hl).2

def ratio (x : Point c) (s : ℝ) (l : ℕ) := (e.β l:ℂ) * cis (e.phase x s l)

lemma ratio_norm (x : Point c) (s : ℝ) (l : ℕ) : ‖e.ratio x s l‖ = e.β l := by
  rw [ratio,norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (e.β_nn l)]

lemma remote_factor (x : Point c) (s : ℝ) {l : ℕ} (hl : c.Q < l) :
    e.factor e.high x s l =
      ∑ k ∈ Finset.range (depth c+1), (e.ratio x s l)^k := by
  rw [factor,Fin.sum_univ_eq_sum_range (e.atom e.high x s l)]
  refine sum_congr rfl fun k _ => ?_
  have hh : l ∉ c.S := fun h => (not_le.mpr hl) (e.legal.ps _ h).2
  simp [atom,high,not_le.mpr hl,core,Many.modify,hh,cis_zero,cis_pow,ratio,mul_pow]

lemma inverse_factor (x : Point c) (s : ℝ) {l : ℕ} (hl : c.Q < l)
    (ht : 0 < depth c) :
    e.factor e.undo x s l = 1 - e.ratio x s l := by
  rw [factor,Fin.sum_univ_eq_sum_range (e.atom e.undo x s l)]
  have h : ∀ k, e.atom e.undo x s l k =
      (if k=0 then 1 else 0) + (if k=1 then -e.ratio x s l else 0) := by
    intro k
    by_cases hk : k=0
    · simp [hk,atom,undo,unitTerm,cis_zero]
    by_cases hk' : k=1
    · simp [hk',atom,undo,hl,ratio]
    simp [atom,undo,hk,hk',unitTerm]
  simp_rw [h]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega)),sub_eq_add_neg]

lemma prod_factor (x : Point c) (s : ℝ) (l : ℕ) (ht : 0 < depth c) :
    e.factor e.high x s l * e.factor e.undo x s l =
      if l ≤ c.Q then 1 else 1 - e.ratio x s l ^ (depth c+1) := by
  split
  · rename_i hl
    rw [e.unit_factor e.high x s (fun k => ite_eq_left hl),
      e.unit_factor e.undo x s (fun k => ite_eq_right (fun h => (not_lt.mpr hl) h.1)),one_mul]
  rename_i hl
  rw [e.remote_factor x s (lt_of_not_ge hl),e.inverse_factor x s (lt_of_not_ge hl) ht,
    ← neg_sub (e.ratio x s l) 1,mul_neg,geom_sum_mul,neg_sub]

end TriangleRv01.Low.Setup
