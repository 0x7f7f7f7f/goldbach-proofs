import Conjectures.Goldbach.RoughShiftExceptionalSet.Part002
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part003

/-! 去掉素数对数权。只把小于等于门槛的反射素数计入误差。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset ArithmeticFunction Real
noncomputable section

def reflected (N : ℕ) : Finset ℕ := (rough N).filter fun m => (N-m).Prime

def slice (B : Finset ℕ) (a b : ℕ) : Finset ℕ := B.filter fun m => a ≤ m ∧ m < b

theorem rough_range {N m : ℕ} (h : m ∈ rough N) : 2 ≤ m ∧ m < N := by
  classical
  exact mem_Ico.mp (mem_filter.mp h).1

theorem bad_subset (N : ℕ) : bad N ⊆ reflected N := by
  intro m hm
  exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.2⟩

theorem Majorant.weighted_nonneg {N D p : ℕ} {w : ℕ → ℝ}
    (hw : Majorant N D w) (hp : p < N) : 0 ≤ weighted N D w p :=
  mul_nonneg vonMangoldt_nonneg (hw.nonneg _ (by omega))

theorem reflected_small {N : ℕ} {S : Finset ℕ} {Q : ℝ}
    (hs : S ⊆ reflected N) (hq : 0 ≤ Q) :
    ((S.filter (fun m => ((N-m:ℕ):ℝ) ≤ Q)).card : ℝ) ≤ Q := by
  have c : (S.filter (fun m => ((N-m:ℕ):ℝ) ≤ Q)).card ≤ (Icc 1 ⌊Q⌋₊).card := by
    apply card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨h,hq'⟩ := mem_filter.mp hm
      have hp := (mem_filter.mp (hs h)).2
      exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hq'⟩
    · intro i hi j hj he
      have hi' := rough_range (mem_filter.mp (hs (mem_filter.mp hi).1)).1
      have hj' := rough_range (mem_filter.mp (hs (mem_filter.mp hj).1)).1
      dsimp at he
      omega
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at c
  exact (Nat.cast_le.mpr c).trans (Nat.floor_le hq)

theorem weighted_lower {N D x y : ℕ} {w : ℕ → ℝ} {S : Finset ℕ} {Q : ℝ}
    (hw : Majorant N D w) (hs : S ⊆ reflected N) (hq : 1 ≤ Q) (hy : y < N)
    (hxy : ∀ m ∈ S, x < N-m ∧ N-m ≤ y) :
    (S.card:ℝ) * log Q ≤
      ∑ p ∈ Ico (x+1) (y+1), weighted N D w p + Q * log Q := by
  have ha : ∑ m ∈ S, weighted N D w (N-m) ≤
      ∑ p ∈ Ico (x+1) (y+1), weighted N D w p := by
    have inj : Set.InjOn (fun m => N-m) S := by
      intro i hi j hj he
      have hi' := rough_range (mem_filter.mp (hs hi)).1
      have hj' := rough_range (mem_filter.mp (hs hj)).1
      dsimp at he
      omega
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
      exact mem_Ico.mpr ⟨(hxy m hm).1,Nat.lt_succ_of_le (hxy m hm).2⟩
    · exact fun p hp _ => hw.weighted_nonneg (by have := mem_Ico.mp hp; omega)
  have hb := mul_le_mul_of_nonneg_right (reflected_small hs (zero_le_one.trans hq))
    (log_nonneg hq)
  apply le_trans _ (add_le_add ha hb)
  simp only [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hr,hp⟩ := mem_filter.mp (hs hm)
  have h := rough_range hr
  split
  · exact le_add_of_nonneg_left (hw.weighted_nonneg (by omega))
  · rename_i hq'
    rw [weighted,Nat.sub_sub_self h.2.le,vonMangoldt_apply_prime hp,add_zero]
    have hl := log_le_log (zero_lt_one.trans_le hq) (le_of_not_ge hq')
    exact hl.trans (le_mul_of_one_le_right ((log_nonneg hq).trans hl) (hw.one_le _ hr))

/-- 界对任意自然数端点有效。覆盖靠近零、越过 N 以及空窗口的情形。 -/
theorem slice_upper {N D : ℕ} {w : ℕ → ℝ} {B : Finset ℕ} {E Q V : ℝ}
    (hn : 1 ≤ N) (hd : D ≤ N) (hE : 0 ≤ E) (hap : APControl N E)
    (hw : Majorant N D w) (hb : B ⊆ reflected N) (hq : 1 ≤ Q)
    (hv : 0 ≤ V) (hv' : density D w ≤ V) (a b : ℕ) :
    ((slice B a b).card:ℝ) * log Q ≤ ((b-a:ℕ):ℝ) * V + 2 * D * E + Q * log Q := by
  let x := N - max b 1
  let y := N - max (min a b) 1
  have hy : y < N := by dsimp [y]; omega
  have hxy : x ≤ y := by dsimp [x,y]; omega
  have hl : y-x ≤ b-a := by dsimp [x,y]; omega
  have hs : slice B a b ⊆ reflected N := (filter_subset _ _).trans hb
  have hi : ∀ m ∈ slice B a b, x < N-m ∧ N-m ≤ y := by
    intro m hm
    have := (mem_filter.mp hm).2
    have := rough_range (mem_filter.mp (hs hm)).1
    dsimp [x,y]
    omega
  refine (weighted_lower hw hs hq hy hi).trans (add_le_add_left ?_ _)
  apply (weighted_upper hxy hy.le hd hE hap hw).trans
  apply add_le_add_left
  rw [← Nat.cast_sub hxy]
  exact (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hv)

end
end ExceptionalSetResearch.RoughShift

/-! 剔除 N 的素因子，保留完整的奇异级数修正。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def oddPrefix (z : ℕ) := (range (z+1)).filter fun p => p.Prime ∧ Odd p
def sieving (N : ℕ) := (oddPrefix (cutoff N)).filter fun p => ¬p ∣ N

def euler (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / ((p:ℝ)-1))

theorem prefix_mem {z p : ℕ} (hp : p ∈ oddPrefix z) :
    p.Prime ∧ 2 < p ∧ p ≤ z := by
  obtain ⟨hr,prime,odd⟩ := mem_filter.mp hp
  have := prime.two_le
  have := Nat.odd_iff.mp odd
  exact ⟨prime,by omega,Nat.le_of_lt_succ (mem_range.mp hr)⟩

theorem sieve_mem {N p : ℕ} (hp : p ∈ sieving N) :
    p.Prime ∧ 2 < p ∧ p ≤ cutoff N := prefix_mem (mem_filter.mp hp).1

theorem euler_nonneg {P : Finset ℕ} (h : ∀ p ∈ P, 2 < p) : 0 ≤ euler P := by
  refine prod_nonneg fun p hp => ?_
  have ht : (2:ℝ) < p := by exact_mod_cast h p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

theorem euler_correction {N : ℕ} (hn : 0 < N) :
    euler (sieving N) ≤ euler (oddPrefix (cutoff N)) * correction N := by
  let P := oddPrefix (cutoff N)
  let T := P.filter fun p => p ∣ N
  let f (p : ℕ) := ((p:ℝ)-1) / ((p:ℝ)-2)
  have hT : T ⊆ N.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hp
    have h := prefix_mem hp'
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1,hd,hn.ne'⟩,h.2.1⟩
  have hf (p : ℕ) (hp : 2 < p) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast hp
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hc : ∏ p ∈ T, f p ≤ correction N := by
    refine prod_le_prod_of_subset_of_one_le₀ hT ?_ ?_
    · exact fun p hp => zero_le_one.trans (hf _ (mem_filter.mp (hT hp)).2)
    · exact fun p hp _ => hf _ (mem_filter.mp hp).2
  have cancel : euler T * ∏ p ∈ T, f p = 1 := by
    rw [euler,← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp (hT hp)).2
    have ha : 0 < (p:ℝ)-1 := by linarith
    have hb : 0 < (p:ℝ)-2 := by linarith
    unfold f
    field_simp
    ring
  have split : euler P = euler T * euler (sieving N) :=
    (prod_filter_mul_prod_filter_not P (fun p => p ∣ N) (fun p => 1-1/((p:ℝ)-1))).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc
    (euler_nonneg fun _ h => (prefix_mem h).2.1))
  change euler (sieving N) ≤ euler P * _
  rw [split,mul_comm (euler T),mul_assoc,cancel,mul_one]

theorem twins_nat : twins =
    ∏' n : ℕ, (1 - if n.Prime ∧ 2 < n then 1 / ((n:ℝ)-1)^2 else 0) := by
  let f (n : ℕ) : ℝ := 1 - if n.Prime ∧ 2 < n then 1 / ((n:ℝ)-1)^2 else 0
  have hs : Function.mulSupport f ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    change f n ≠ 1 at hn
    by_contra hp
    change ¬n.Prime at hp
    simp [f,hp] at hn
  apply Eq.trans _ (tprod_subtype_eq_of_mulSupport_subset hs)
  unfold twins
  refine tprod_congr fun p => ?_
  by_cases h : 2 < p.1 <;> simp [f,p.property,h]

theorem cover_eq {D m : ℕ} {w : ℕ → ℝ} (hm : 0 < m)
    (hs : ∀ d, w d ≠ 0 → d ∈ moduli D) :
    cover D w m = ∑ d ∈ m.divisors, w d := by
  rw [cover,← sum_filter]
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩) ?_
  intro d hd hn
  by_contra hne
  exact hn (mem_filter.mpr ⟨hs d hne,(Nat.mem_divisors.mp hd).1⟩)

theorem majorant_of_sandwich {N : ℕ} {w : ℕ → ℝ} (hn : 2 ≤ N)
    (ha : ∀ d, |w d| ≤ 1)
    (hs : ∀ d, w d ≠ 0 → d ∈ moduli (level N) ∧ d.primeFactors ⊆ sieving N)
    (hb : ∀ m : ℕ, m ≠ 0 → (if ∀ p ∈ sieving N, ¬p ∣ m then (1:ℝ) else 0) ≤
      ∑ d ∈ m.divisors, w d) : Majorant N (level N) w := by
  have he (m : ℕ) (h : 0 < m) := cover_eq h (fun d hd => (hs d hd).1)
  refine ⟨fun d _ => ha d,?_,?_,?_⟩
  · intro d hd hw
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    apply Nat.coprime_of_dvd'
    intro p hp hpn hpd
    have h := (hs d hw).2 (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd'.ne'⟩)
    exact ((mem_filter.mp h).2 hpn).elim
  · intro m hm
    rw [he m hm]
    apply le_trans _ (hb m hm.ne')
    split <;> norm_num
  · intro m hm
    have hm' : 0 < m := by have := rough_range hm; omega
    have hav : ∀ p ∈ sieving N, ¬p ∣ m := by
      intro p hp hd
      have hp' := sieve_mem hp
      have hge : (N:ℝ)^alpha ≤ (p:ℝ) := (mem_filter.mp hm).2 p
        (Nat.mem_primeFactors.mpr ⟨hp'.1,hd,hm'.ne'⟩)
      exact (cutoff_lt hn).not_ge (hge.trans (Nat.cast_le.mpr hp'.2.2))
    rw [he m hm']
    simpa only [ite_eq_left hav] using hb m hm'.ne'

end
end ExceptionalSetResearch.RoughShift

/-! 用截断前的有限乘积给出下界。乘积上限取到 N，所有整除 N 的素数都已计入。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real
noncomputable section

def twinAt (p : ℕ) : ℝ := 1 - if p.Prime ∧ 2 < p then 1/((p:ℝ)-1)^2 else 0

theorem twin_cap (hm : Multipliable twinAt) (P : Finset ℕ) : twins ≤ ∏ p ∈ P, twinAt p := by
  rw [twins_nat]
  refine le_of_tendsto hm.hasProd ?_
  filter_upwards [eventually_ge_atTop P] with T ht
  apply prod_le_prod_of_subset_of_le_one₀ ht
  · intro p _
    unfold twinAt
    split
    · rename_i hp
      have h : 2 < (p:ℝ) := by exact_mod_cast hp.2
      exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith))
    · norm_num
  · intro p _ _
    apply sub_le_self
    split <;> positivity

theorem singular_product {N : ℕ} (hn : 2 ≤ N) (he : Even N) (hm : Multipliable twinAt) :
    singular N ≤ ∏ p ∈ upto N, (1 + primeTerm N p) := by
  let f (p : ℕ) : ℝ := if p = 2 then 2 else 1
  let g (p : ℕ) : ℝ := if p ∣ N ∧ 2 < p then ((p:ℝ)-1)/((p:ℝ)-2) else 1
  have hf : (∏ p ∈ upto N, f p) = 2 := by
    have hp : 2 ∈ upto N := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
    simp [f,prod_ite_eq',hp]
  have hg : (∏ p ∈ upto N, g p) = correction N := by
    have hs : (upto N).filter (fun p => p ∣ N ∧ 2 < p) =
        N.primeFactors.filter (fun p => 2 < p) := by
      ext p
      constructor
      · intro h
        obtain ⟨hp,hd,h₂⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,by omega⟩,h₂⟩
      · intro h
        obtain ⟨hp,h₂⟩ := mem_filter.mp h
        obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)),hpr⟩,hd,h₂⟩
    unfold g
    rw [← prod_filter,hs]
    rfl
  have hterm (p : ℕ) (hp : p ∈ upto N) : 1 + primeTerm N p = f p * twinAt p * g p := by
    have hpr := (mem_filter.mp hp).2
    by_cases h₂ : p = 2
    · subst p
      norm_num [primeTerm,twinAt,f,g,he.two_dvd]
    have h₃ : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm h₂)
    have h : 2 < (p:ℝ) := by exact_mod_cast h₃
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have hh : 0 < (p:ℝ)-2 := by linarith
    by_cases hd : p ∣ N
    · simp only [f,g,primeTerm,twinAt,h₂,h₃,hpr,hd,ite_true,ite_false,and_self,one_mul]
      field_simp
      ring
    · simp [primeTerm,twinAt,f,g,h₂,h₃,hpr,hd,sub_eq_add_neg,neg_div]
  rw [prod_congr rfl hterm,prod_mul_distrib,prod_mul_distrib,hf,hg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (twin_cap hm _) (by norm_num))
    (zero_le_one.trans (correction_ge N))

def seriesBudget (N : ℕ) : ℝ :=
  ∑ S ∈ (upto N).powerset, sqrt (den S) * |blockTerm N S|

theorem series_loss {N D : ℕ} (hd : 0 < D) (hdn : D ≤ N) :
    (∏ p ∈ upto N, (1 + primeTerm N p)) - partialSeries N D ≤ seriesBudget N / sqrt D := by
  have hi : rIndex D = (upto N).powerset.filter (fun S => den S ≤ D) := by
    ext S
    rw [rIndex_iff,mem_filter]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨prime_set_of_mem h.1,h.2⟩⟩
    exact (mem_filter.mp (rIndex_iff.mpr ⟨h.1,h.2.trans hdn⟩)).1
  rw [partialSeries,hi,sum_filter,prod_one_add,← sum_sub_distrib,
    le_div_iff₀' (by positivity : 0 < sqrt (D:ℝ)),mul_sum]
  apply sum_le_sum
  intro S _
  change sqrt (D:ℝ) * (blockTerm N S - (if den S ≤ D then blockTerm N S else 0)) ≤ _
  split
  · rw [sub_self,mul_zero]
    positivity
  · rename_i h
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge h))) (abs_nonneg _))

end
end ExceptionalSetResearch.RoughShift
