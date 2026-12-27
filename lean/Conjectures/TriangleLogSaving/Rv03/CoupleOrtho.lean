import Conjectures.TriangleLogSaving.Rv03.CoupleMean

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Finset
open scoped Classical ComplexConjugate

variable {K p q n m : ℕ} {s : Finset ℕ}

/- A prime row remembers the full smooth part and the one remaining
   coordinate of the rough part. Hence two equal rows have equal labels. -/
lemma rough_recover (hn : n ∈ PrimeRows.I K) (hr : 1 < rough q n)
    (he : ∀ j ∈ PrimeRows.I K, row q n j = row q m j) :
    rough q n = rough q m := by
  have h0 : 0 < n := (memI.mp hn).1
  have hj := memI.mpr ⟨hr.le,(r_le q n).trans (memI.mp hn).2⟩
  have h := he _ hj
  have ho := r_out (r_free _ h0) hr
  rw [row,row,ite_eq_right ho,ite_eq_right ho,ite_eq_left (And.intro rfl hr)] at h
  by_contra hh
  simp [hh] at h

lemma row_unique (hq : q ≤ K) (hn : n ∈ PrimeRows.I K) (hm : m ∈ PrimeRows.I K)
    (he : ∀ j ∈ PrimeRows.I K, row q n j = row q m j) : n = m := by
  have ha : 0 < n := (memI.mp hn).1
  have hb : 0 < m := (memI.mp hm).1
  have hs : smooth q n = smooth q m := by
    refine prod_congr rfl fun j hj => ?_
    obtain ⟨hp,hl⟩ := PrimeRows.mem.mp hj
    have h := he j (memI.mpr ⟨hp.pos,hl.trans hq⟩)
    simp only [row,ite_eq_left hj,Int.ofNat_inj] at h
    rw [show n.factorization j = m.factorization j by exact_mod_cast h]
  have hr : rough q n = rough q m := by
    by_cases h1 : 1 < rough q n
    · exact rough_recover hn h1 he
    by_cases h2 : 1 < rough q m
    · exact (rough_recover hm h2 (fun j hj => (he j hj).symm)).symm
    have := r_pos q ha
    have := r_pos q hb
    omega
  exact (reconstruct q ha).symm.trans (by rw [hs,hr,reconstruct _ hb])

lemma pair_e (u v : ℝ) : e u * conj (e v) = e (u-v) := by
  rw [e,e,e,←Complex.exp_conj,←Complex.exp_add]
  simp [mul_add,sub_eq_add_neg]

lemma wave_ortho (hq : q ≤ K) (hn : n ∈ PrimeRows.I K) (hm : m ∈ PrimeRows.I K) :
    (∫ x : X K, e (angle q x n) * conj (e (angle q x m)) ∂μ K) =
      if n = m then 1 else 0 := by
  let k : ℕ → ℤ := fun i => delta n i - delta m i
  have hh (a : ℕ → ℝ) : dot K k a = a n - a m := by
    simp [dot,k,delta,sub_mul,sum_sub_distrib,hn,hm]
  have hr : rel K q k ↔ n = m := by
    constructor
    · intro h
      apply row_unique hq hn hm
      intro j hj
      have hj' := h j hj
      simpa [col,k,delta,sub_mul,sum_sub_distrib,hn,hm,sub_eq_zero] using hj'
    rintro rfl
    intro j _
    simp [col,k]
  simp_rw [pair_e,←hh]
  rw [integral_wave hq]
  by_cases he : n = m <;> simp only [hr,he,↓reduceIte]

def term (q : ℕ) (c : ℕ → ℂ) (n : ℕ) (x : X K) := c n * e (angle q x n)
def poly (q : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (x : X K) := ∑ n ∈ s, term q c n x

lemma term_cont (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : Continuous (term (K:=K) q c n) := by
  unfold term e angle coord
  split_ifs <;> fun_prop

lemma poly_cont (q : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (poly (K:=K) q s c) :=
  continuous_finsetSum _ fun n _ => term_cont q c n

lemma on_cube {E : Type} [NormedAddCommGroup E] {f : X K → E}
    (h : Continuous f) : Integrable f (μ K) := by
  rw [cube_law]
  exact Osc.cube_int h

lemma term_pair (hq : q ≤ K) (hn : n ∈ PrimeRows.I K) (hm : m ∈ PrimeRows.I K)
    (c : ℕ → ℂ) :
    (∫ x : X K, term q c n x * conj (term q c m x) ∂μ K) =
      if n = m then c n * conj (c m) else 0 := by
  have he (x : X K) : term q c n x * conj (term q c m x) =
      c n * conj (c m) * (e (angle q x n) * conj (e (angle q x m))) := by
    rw [term,term,map_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,wave_ortho hq hn hm]
  split <;> simp

lemma poly_energy (hq : q ≤ K) (hs : s ⊆ PrimeRows.I K) (c : ℕ → ℂ) :
    (∫ x : X K, ‖poly q s c x‖^2 ∂μ K) = ∑ n ∈ s, ‖c n‖^2 := by
  have hpair (n : ℕ) (hn : n ∈ s) :
      (∫ x : X K, term q c n x * conj (poly q s c x) ∂μ K) = c n * conj (c n) := by
    simp only [poly,map_sum,mul_sum]
    rw [integral_finsetSum]
    · exact (sum_congr rfl fun m hm => term_pair hq (hs hn) (hs hm) c).trans
        (by simp [hn])
    exact fun m _ => on_cube ((term_cont q c n).mul (term_cont q c m).star)
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_sum]
  simp only [Complex.ofReal_pow,←Complex.mul_conj']
  have he (x : X K) : poly q s c x * conj (poly q s c x) =
      ∑ n ∈ s, term q c n x * conj (poly q s c x) := sum_mul .. 
  simp_rw [he]
  rw [integral_finsetSum]
  · exact sum_congr rfl hpair
  exact fun n _ => on_cube ((term_cont q c n).mul (poly_cont q s c).star)

end TriangleRv03
end
