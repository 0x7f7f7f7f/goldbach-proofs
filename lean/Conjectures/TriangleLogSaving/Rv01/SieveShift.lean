import Conjectures.TriangleLogSaving.Rv01.SieveIntegral

noncomputable section
namespace TriangleRv01.Sieve
open Finset MeasureTheory Real PrimeRows
open scoped Classical
variable {c : Case} {s : Finset ℕ} {p l n m : ℕ} {a : ℝ}

def avoid (s : Finset ℕ) (n : ℕ) := ∀ l ∈ s, ¬ l ∣ n

lemma avoid_free : avoid (P p) n ↔ free p n := by
  constructor
  · intro h l hl hd
    exact lt_of_not_ge fun he => h l (memP.mpr ⟨hl,he⟩) hd
  intro h l hl hd
  obtain ⟨hp,he⟩ := memP.mp hl
  exact (h l hp hd).not_ge he

lemma avoid_mul (hs : s ⊆ P p) (hl : l ∉ s) (hp : l.Prime) :
    avoid s (l*m) ↔ avoid s m := by
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_right hd _)
  intro h q hq hd
  have hq' := (memP.mp (hs hq)).1
  rcases hq'.dvd_or_dvd hd with he|he
  · exact hl ((Nat.prime_dvd_prime_iff_eq hq' hp).mp he ▸ hq)
  exact h q hq he

lemma pt_move (a : ℝ) (hl : 0 < l) (hm : 0 < m) :
    pt a (l*m) = pt (a+log l) m := by
  rw [pt,pt,Nat.cast_mul,log_mul (by positivity) (by positivity),add_assoc]

namespace Probe
variable (d : Probe c)

def clean (s : Finset ℕ) (a : ℝ) := (d.rows a).filter (avoid s)
def value (s : Finset ℕ) (a : ℝ) := ∑ n ∈ d.clean s a, d.term a n
def error (s : Finset ℕ) (a : ℝ) := d.value s a - (rho s:ℂ)*d.segment d.u d.v

lemma clean_mem : n ∈ d.clean s a ↔
    ((1 ≤ n ∧ n ≤ c.K) ∧ d.u ≤ pt a n ∧ pt a n ≤ d.v) ∧ avoid s n := by
  rw [clean,mem_filter,rows_mem]

lemma clean_insert (s : Finset ℕ) (l : ℕ) (a : ℝ) :
    d.clean (insert l s) a = (d.clean s a).filter (fun n => ¬l ∣ n) := by
  ext n
  rw [mem_filter,clean_mem,clean_mem]
  simp only [avoid,forall_mem_insert]
  tauto

lemma clean_mul (hk : 0 < c.K) (hs : s ⊆ P c.p) (hl : l ∉ s)
    (hp : l.Prime) (ha : 0 ≤ a) (hm : 0 < m) :
    l*m ∈ d.clean s a ↔ m ∈ d.clean s (a+log l) := by
  rw [clean_mem,clean_mem,pt_move a hp.pos hm,avoid_mul hs hl hp]
  constructor
  · rintro ⟨⟨⟨_,hM⟩,hw⟩,he⟩
    exact ⟨⟨⟨hm, (Nat.le_mul_of_pos_left _ hp.pos).trans hM⟩,hw⟩,he⟩
  rintro ⟨⟨_,hu,hv⟩,he⟩
  have hn := Nat.mul_pos hp.pos hm
  refine ⟨⟨⟨hn,?_⟩,hu,hv⟩,he⟩
  rw [← pt_move a hp.pos hm,pt] at hv
  have ht : log (↑(l*m):ℝ) ≤ c.H := by linarith [d.last]
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)).mp ht)

lemma multiples_value (hk : 0 < c.K) (hs : s ⊆ P c.p) (hl : l ∉ s)
    (hp : l.Prime) (ha : 0 ≤ a) :
    (∑ n ∈ (d.clean s a).filter (l ∣ ·), d.term a n) =
      (l:ℂ)⁻¹ * d.value s (a+log l) := by
  rw [value,mul_sum]
  symm
  refine sum_bij (fun m _ => l*m) ?_ ?_ ?_ ?_
  · intro m hm
    have hm' : 0 < m := (d.clean_mem.mp hm).1.1.1
    exact mem_filter.mpr ⟨(d.clean_mul hk hs hl hp ha hm').mpr hm,dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro n hn
    obtain ⟨hn,m,rfl⟩ := mem_filter.mp hn
    have hm : 0 < m := Nat.pos_of_mul_pos_left (d.clean_mem.mp hn).1.1.1
    exact ⟨m,(d.clean_mul hk hs hl hp ha hm).mp hn,rfl⟩
  intro m hm
  have hm' : 0 < m := (d.clean_mem.mp hm).1.1.1
  rw [term,term,pt_move a hp.pos hm',Nat.cast_mul,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

lemma insert_error (hk : 0 < c.K) (hs : s ⊆ P c.p) (hl : l ∉ s)
    (hp : l.Prime) (ha : 0 ≤ a) :
    d.error (insert l s) a = d.error s a - (l:ℂ)⁻¹ * d.error s (a+log l) := by
  have he : d.value (insert l s) a = d.value s a - (l:ℂ)⁻¹*d.value s (a+log l) := by
    rw [← d.multiples_value hk hs hl hp ha,eq_sub_iff_add_eq,add_comm]
    unfold value
    rw [clean_insert]
    exact sum_filter_add_sum_filter_not _ _ _
  rw [error,error,error,he,rho,prod_insert hl,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,rho]
  ring

lemma bound_shift (l : ℕ) (a : ℝ) :
    d.bound a + (l:ℝ)⁻¹ * d.bound (a+log l) = d.bound a * (1+ratio (delta c) l) := by
  rw [bound,bound,show a+log l-d.u = a-d.u+log l by ring,mul_add (delta c),
    exp_add,ratio]
  ring

lemma control (h : Stage c) (hs : s ⊆ P c.p) (ha : 0 ≤ a) :
    ‖d.error s a‖ ≤ d.bound a * price s := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have he : d.clean ∅ a = d.rows a := by
      ext n
      simp [clean,avoid]
    simpa [error,value,he,rho,price] using d.basic h ha
  | @insert l s hl ih =>
    have hp := hs (mem_insert_self l s)
    have hs' := (subset_insert l s).trans hs
    have hk : 0 < c.K := lt_of_lt_of_le (by decide : 0 < 1000) h.time.large
    rw [insert_error d hk hs' hl (memP.mp hp).1 ha]
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    have ha' : 0 ≤ a + log l := by linarith [log_natCast_nonneg l]
    apply (add_le_add (ih hs' ha) (mul_le_mul_of_nonneg_left (ih hs' ha') (by positivity))).trans
    rw [← mul_assoc (l:ℝ)⁻¹,← add_mul,d.bound_shift,price,price,prod_insert hl,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.ratio_sum hp) (price_nn s)) (d.bound_nn _)

lemma approx (h : Stage c) (hu : c.Y ≤ d.u) :
    ‖(∑ n ∈ c.band d.u d.v, d.f (log n) / (n:ℂ)) -
      (c.density:ℂ) * ∫ y in Set.Icc d.u d.v, d.f y‖ ≤ d.B * exp (-(60*c.Z)) := by
  have he : d.clean (P c.p) 0 = c.band d.u d.v := by
    ext n
    rw [clean_mem,Case.band,mem_filter,mem_Icc,avoid_free]
    simp only [pt,zero_add]
    tauto
  have hh := (d.control h (Subset.refl (P c.p)) (le_refl 0)).trans (h.approx_price hu d.pos)
  rw [error,value,he,segment,intervalIntegral.integral_of_le d.order,
    ← integral_Icc_eq_integral_Ioc] at hh
  simpa only [term,pt,zero_add,Case.density,rho] using hh

end Probe
end TriangleRv01.Sieve
end
