import Conjectures.TriangleLogSaving.Rv01.DiskRows

noncomputable section
namespace TriangleRv01.Circle.Plan
open PrimeRows Low Finset
open scoped Classical
variable {c : Case} (a : Plan c) {r k l n : ℕ}

def low := (Icc 1 c.K).filter fun l => smooth a.e.q l = l ∧ Real.log l ≤ c.Z
def strip (c : Case) (r k : ℕ) := Real.log r + shift c k

lemma low_mem : l ∈ a.low ↔ 1 ≤ l ∧ l ≤ c.K ∧ smooth a.e.q l = l ∧ Real.log l ≤ c.Z := by
  simp only [low,mem_filter,mem_Icc,and_assoc]

lemma p_out : c.p ∉ P a.e.q := by
  intro h
  have hh := (mem_prime.mp h).2
  have hp := a.e.legal.prime.pos
  have := a.prev
  omega

lemma p_zero (hl : l ∈ a.low) : l.factorization c.p = 0 := by
  have he := s_fact a.e.q l c.p
  rw [(a.low_mem.mp hl).2.2.1,if_neg a.p_out] at he
  exact he

lemma factors (hr : r ∈ a.rows) (hk : k ∈ a.e.layers) (hl : l ∈ a.low) :
    rough a.e.q (r*c.p^k*l) = r*c.p^k ∧ smooth a.e.q (r*c.p^k*l) = l ∧
    (r*c.p^k*l).factorization c.p = k ∧ Real.log (r*c.p^k*l:ℕ) = Real.log l + strip c r k := by
  obtain ⟨h₁,_,hf⟩ := a.row_mem hr
  obtain ⟨h₂,hl',hs,_⟩ := a.low_mem.mp hl
  have hp := Nat.mul_pos h₁ (pow_pos a.e.legal.prime.pos k)
  have hq := Many.rough_part (a.e.layer_free hf hk) hp (Many.encode a.e.q c.K l)
  rw [Many.encode_part hl',hs] at hq
  have ht := Many.rough_mul a.e.q (Nat.mul_pos hp h₂)
  rw [hq] at ht
  refine ⟨hq,Nat.mul_left_cancel hp ht,?_,?_⟩
  · rw [Nat.factorization_mul hp.ne' (Nat.ne_of_gt h₂),Finsupp.add_apply,a.p_zero hl,
      Nat.add_zero,a.e.val_mul h₁ hf]
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne')
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h₂)),a.e.log_mul h₁,strip,add_comm]

lemma unpack (hn : n ∈ Icc 1 c.K) (hh : c.keep n) :
    rough c.p n ∈ a.rows ∧ n.factorization c.p ∈ a.e.layers ∧
    smooth a.e.q n ∈ a.low ∧ rough c.p n*c.p^(n.factorization c.p)*smooth a.e.q n = n := by
  obtain ⟨hp,hk⟩ := mem_Icc.mp hn
  have h₁ := (r_le c.p n).trans hk
  have h₂ := (Nat.le_of_dvd hp (s_dvd a.e.q hp)).trans hk
  have hs : smooth a.e.q (smooth a.e.q n) = smooth a.e.q n := by
    have ht := Many.smooth_part (Many.encode a.e.q c.K n)
    rw [Many.encode_part hk] at ht
    exact ht
  refine ⟨band_mem.mpr ⟨r_pos _ hp,h₁,r_free _ hp,Real.log_natCast_nonneg _,?_⟩,
    a.e.layer_mem.mpr ⟨fun he => (a.p_out (he.symm ▸ a.e.p_mem)).elim,hh.2⟩,
    a.low_mem.mpr ⟨Nat.pos_of_ne_zero (s_ne _ _),h₂,hs,?_⟩,?_⟩
  · exact Real.log_le_log (Nat.cast_pos.mpr (r_pos _ hp)) (Nat.cast_le.mpr h₁)
  · rw [a.prev]
    exact hh.1
  rw [a.prev,mul_assoc,← smooth_step a.e.legal.prime,Many.rough_mul _ hp]

def triples := ((a.rows ×ˢ a.e.layers) ×ˢ a.low).filter
  (fun p => Real.log p.2 + strip c p.1.1 p.1.2 ≤ c.H)

lemma triple_mem : ((r,k),l) ∈ a.triples ↔ r ∈ a.rows ∧ k ∈ a.e.layers ∧
    l ∈ a.low ∧ Real.log l + strip c r k ≤ c.H := by
  simp only [triples,mem_filter,mem_product,and_assoc]

lemma triple_range (hr : r ∈ a.rows) (hk : k ∈ a.e.layers) (hl : l ∈ a.low)
    (h : Real.log l + strip c r k ≤ c.H) : r*c.p^k*l ∈ Icc 1 c.K := by
  have hp := Nat.mul_pos (Nat.mul_pos (a.row_mem hr).1 (pow_pos a.e.legal.prime.pos k))
    (a.low_mem.mp hl).1
  rw [← (a.factors hr hk hl).2.2.2] at h
  exact mem_Icc.mpr ⟨hp,log_bound hp h a.e.K_pos⟩

lemma regroup (F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 c.K, if c.keep n then F n else 0) =
    ∑ r ∈ a.rows, ∑ k ∈ a.e.layers, ∑ l ∈ a.low,
      if Real.log l + strip c r k ≤ c.H then F (r*c.p^k*l) else 0 := by
  have he : (∑ n ∈ (Icc 1 c.K).filter c.keep, F n) =
      ∑ i ∈ a.triples, F (i.1.1*c.p^i.1.2*i.2) := by
    refine sum_bij' (fun n _ => ((rough c.p n,n.factorization c.p),smooth a.e.q n))
      (fun i _ => i.1.1*c.p^i.1.2*i.2) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hm,hk⟩ := mem_filter.mp hn
      obtain ⟨hr,ht,hl,he⟩ := a.unpack hm hk
      refine a.triple_mem.mpr ⟨hr,ht,hl,?_⟩
      rw [← (a.factors hr ht hl).2.2.2,he]
      exact Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hm).1)
        (Nat.cast_le.mpr (mem_Icc.mp hm).2)
    · rintro ⟨⟨r,k⟩,l⟩ hi
      obtain ⟨hr,hk,hl,hh⟩ := a.triple_mem.mp hi
      obtain ⟨_,hs,hf,_⟩ := a.factors hr hk hl
      refine mem_filter.mpr ⟨a.triple_range hr hk hl hh,?_⟩
      change c.keep (r*c.p^k*l)
      rw [Case.keep,← a.prev,hs,hf]
      exact ⟨(a.low_mem.mp hl).2.2.2,(a.e.layer_mem.mp hk).2⟩
    · intro n hn
      exact (a.unpack (mem_filter.mp hn).1 (mem_filter.mp hn).2).2.2.2
    · rintro ⟨⟨r,k⟩,l⟩ hi
      obtain ⟨hr,hk,hl,hh⟩ := a.triple_mem.mp hi
      obtain ⟨hq,hs,hf,_⟩ := a.factors hr hk hl
      have hm := (mem_Icc.mp (a.triple_range hr hk hl hh)).1
      have ht := rr a.e.q_le hm
      rw [hq,a.e.row_rest (a.row_mem hr).1 (a.row_mem hr).2.2 hk] at ht
      simp only [ht.symm,hs,hf]
    · intro n hn
      exact congrArg F (a.unpack (mem_filter.mp hn).1 (mem_filter.mp hn).2).2.2.2.symm
  rw [← sum_filter,he]
  simp only [triples,sum_filter,sum_product]

end TriangleRv01.Circle.Plan
end
