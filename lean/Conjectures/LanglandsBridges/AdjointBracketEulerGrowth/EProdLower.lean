import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EProdStep

/-! The padding step in Jihao Liu, Theorem 37.1. First use the linear
coefficient at k, then any number of pairs and at most one singleton.
The three indices are distinct, since k is at least three. -/

noncomputable section
open scoped Classical
open PowerSeries
namespace ABEG.Passage

variable {f : PS} {j : ℕ}

theorem Good.increase (hf : Good f) (hj : 0 < j) (n : ℕ) :
    coeff n f ≤ coeff n (f * block j) := by
  rw [coeff_step f hj]
  apply le_add_of_nonneg_right
  split
  · split
    · exact hf.nonneg _
    · exact (hf.step hj).nonneg _
  · exact le_rfl

theorem Good.increase_pow (hf : Good f) (hj : 0 < j) (n m : ℕ) :
    coeff n f ≤ coeff n (f * block j ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← mul_assoc]
    exact ih.trans ((hf.power hj _).increase hj _)

theorem Good.main_coeff (hf : Good f) (hj : 0 < j) (m : ℕ) :
    coeff j (f * block j ^ m) = coeff j f + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← mul_assoc,coeff_step _ hj,ih,ite_eq_left le_rfl,Nat.sub_self,
      Nat.cast_succ,← add_assoc]
    split
    · rw [(hf.power hj m).base]
    · rw [((hf.power hj m).step hj).base]

private theorem raise_pairs (hf : Good f) {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    coeff n f ≤ coeff (n+2*r) (f * block 2 ^ m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ',← mul_assoc]
  refine le_trans ?_ ((hf.step (by decide : 0 < 2)).increase_pow (by decide) _ _)
  induction r with
  | zero => simpa only [mul_zero,add_zero] using hf.increase (by decide : 0 < 2) n
  | succ r ih =>
    have he : ¬ Odd 2 := by rw [Nat.odd_iff]; decide
    rw [coeff_step f (by decide : 0 < 2),ite_eq_left (by omega),ite_eq_right he,
      show n + 2 * (r+1) - 2 = n + 2*r by omega]
    exact ih.trans (le_add_of_nonneg_left (hf.nonneg _))

private theorem raise_one (hf : Good f) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    coeff n f ≤ coeff (n+1) (f * block 1 ^ m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ',← mul_assoc]
  refine le_trans ?_ ((hf.step (by decide : 0 < 1)).increase_pow (by decide) _ _)
  have he : Odd 1 := by rw [Nat.odd_iff]
  rw [coeff_step f (by decide : 0 < 1),ite_eq_left (by omega),ite_eq_left he,Nat.add_sub_cancel]
  exact le_add_of_nonneg_left (hf.nonneg _)

theorem pad (hf : Good f) {k n a b : ℕ} (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) :
    coeff k f ≤ coeff n (f * block 2 ^ b * block 1 ^ a) := by
  have he := raise_pairs hf hb k ((n-k)/2)
  have ht := hf.power (by decide : 0 < 2) b
  rcases Nat.mod_two_eq_zero_or_one (n-k) with h|h
  · rw [show k + 2 * ((n-k)/2) = n by omega] at he
    exact he.trans (ht.increase_pow (by decide) _ _)
  · refine he.trans ?_
    have hp := raise_one ht ha (k + 2 * ((n-k)/2))
    rwa [show k + 2 * ((n-k)/2) + 1 = n by omega] at hp

theorem lower (e : ℕ → ℕ) (h1 : 0 < e 1) (h2 : 0 < e 2)
    {k n : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) : (e k : ℝ) ≤ prodCoef e n := by
  let s := Finset.Icc 1 n
  let v (i : ℕ) := block i ^ e i
  have ha : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hb : 2 ∈ s.erase 1 := Finset.mem_erase.mpr
    ⟨by decide,Finset.mem_Icc.mpr ⟨by decide,by omega⟩⟩
  have hc : k ∈ (s.erase 1).erase 2 := by
    simp only [Finset.mem_erase,s,Finset.mem_Icc]
    omega
  let r := ((s.erase 1).erase 2).erase k
  have hr : Good (segment e r) := by
    apply good_segment
    intro i hi
    simp only [r,Finset.mem_erase,s,Finset.mem_Icc] at hi
    omega
  change (e k : ℝ) ≤ coeff n (∏ i ∈ s, v i)
  rw [← Finset.prod_erase_mul _ v ha,← Finset.prod_erase_mul _ v hb,
    ← Finset.prod_erase_mul _ v hc]
  have hpos : 0 < k := by omega
  refine le_trans ?_ (pad (hr.power hpos (e k)) hkn h1 h2)
  rw [hr.main_coeff hpos]
  exact le_add_of_nonneg_left (hr.nonneg _)

end ABEG.Passage
