import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPairs

namespace AdjacentPair.Walk.Selberg
open Finset
open scoped Classical
noncomputable section

variable {M N W : ℕ} {a l r z : ℤ} {f : ℤ → ℝ}

theorem cycle_add (hm : 0 < M) (hf : Per M f) (a : ℤ) :
    cycle M (fun x => f (a+x)) = cycle M f := by
  simpa using cycle_affine hm (Nat.coprime_one_right M) hf a

theorem cycle_same (hm : 0 < M) (hn : 0 < N) (hf : Per M f) (hg : Per N f) :
    cycle M f = cycle N f := by
  have h := av_comm (range M) (range N) (fun x y => f ((x:ℤ)+y))
  have hx (x : ℕ) : av (range N) (fun y => f ((x:ℤ)+y)) = cycle N f := cycle_add hn hg _
  have hy (y : ℕ) : av (range M) (fun x => f ((x:ℤ)+y)) = cycle M f := by
    simp_rw [add_comm _ (y:ℤ)]
    exact cycle_add hm hf _
  simp_rw [hx,hy] at h
  rw [av_const ⟨0,mem_range.mpr hm⟩,av_const ⟨0,mem_range.mpr hn⟩] at h
  exact h.symm

theorem grid_motion (h : ∀ x, |f x| ≤ 1) (hz : 0 ≤ z) (hw : (W:ℤ) ∣ z) :
    |av (grid W a l r) (fun x => f (x+z)) - av (grid W a l r) f| ≤
      2 * z / (grid W a l r).card := by
  let I := grid W a l r
  let J := I.image (· + z)
  have he : z ≡ 0 [ZMOD (W:ℤ)] := Int.modEq_zero_iff_dvd.mpr hw
  have hj : J \ I ⊆ Ioc r (r+z) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    obtain ⟨ha,hb⟩ := mem_Icc.mp hy1
    have he' : y+z ≡ a [ZMOD (W:ℤ)] := by simpa using hy2.add he
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun hn => h2 (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hn⟩,he'⟩),by omega⟩
  have hi : I \ J ⊆ Ico l (l+z) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    obtain ⟨hy1,hy2⟩ := mem_filter.mp h1
    obtain ⟨ha,hb⟩ := mem_Icc.mp hy1
    have he' : x-z ≡ a [ZMOD (W:ℤ)] := by simpa using hy2.sub he
    exact mem_Ico.mpr ⟨ha,lt_of_not_ge fun hn => h2 (mem_image.mpr
      ⟨x-z,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he'⟩,sub_add_cancel _ _⟩)⟩
  have hj' : ((J \ I).card:ℝ) ≤ z := by
    have h' := card_le_card hj
    rw [Int.card_Ioc] at h'
    exact_mod_cast (show ((J \ I).card:ℤ) ≤ z by omega)
  have hi' : ((I \ J).card:ℝ) ≤ z := by
    have h' := card_le_card hi
    rw [Int.card_Ico] at h'
    exact_mod_cast (show ((I \ J).card:ℤ) ≤ z by omega)
  have hbound (T : Finset ℤ) : |∑ x ∈ T, f x| ≤ T.card := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => h x)).trans_eq ?_)
    simp
  rw [av_apply,av_apply,← sub_div,abs_div,abs_of_nonneg
    (Nat.cast_nonneg _ : (0:ℝ) ≤ I.card)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_image (f := f) (show Set.InjOn (· + z) ↑I from fun _ _ _ _ h => add_right_cancel h)]
  have hh : ∑ x ∈ J, f x - ∑ x ∈ I, f x = ∑ x ∈ J \ I, f x - ∑ x ∈ I \ J, f x := by
    rw [sum_sdiff_sub_sum_sdiff]
  rw [hh]
  exact (abs_sub _ _).trans ((add_le_add ((hbound _).trans hj') ((hbound _).trans hi')).trans_eq
    (two_mul (z:ℝ)).symm)

theorem grid_period (hm : 0 < M) (hw : M.Coprime W) (h : ∀ x, |f x| ≤ 1)
    (hf : Per M f) (hi : (grid W a l r).Nonempty) :
    |av (grid W a l r) f - cycle M f| ≤ 2 * M * W / (grid W a l r).card := by
  let I := grid W a l r
  have he : av (range M) (fun i => av I (fun x => f (x+W*i))) = cycle M f := by
    rw [av_comm]
    have hh (x : ℤ) : av (range M) (fun i => f (x+W*i)) = cycle M f := cycle_affine hm hw hf _
    simp_rw [hh]
    exact av_const hi _
  rw [← he,abs_sub_comm,← av_const (show (range M).Nonempty from ⟨0,mem_range.mpr hm⟩)
    (av I f),← av_sub]
  refine av_abs_le.trans ?_
  apply le_trans _ (av_const ⟨0,mem_range.mpr hm⟩ _).le
  apply av_mono
  intro i hi'
  refine (grid_motion h (by positivity : 0 ≤ (W:ℤ) * i) (dvd_mul_right _ _)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  rw [mul_comm (W:ℝ),← mul_assoc]
  have hi'' := (mem_range.mp hi').le
  gcongr

variable {ι : Type*} [Fintype ι] {P : Pool} {R : ℕ}

abbrev Words (P : Pool) (R : ℕ) := ↥(divs P R) × ↥(divs P R)

def word (c : ι → ℤ) (u : ι → Words P R) (x : ℤ) :=
  ∏ i, feature (u i).1 (x+c i) * feature (u i).2 (x+c i)

def period (u : ι → Words P R) := ∏ i, modulus (u i).1 * modulus (u i).2

theorem word_expand (P : Pool) (R : ℕ) (c : ι → ℤ) (x : ℤ) :
    batch P c (fun _ => (R,R)) x = ∑ u : ι → Words P R, word c u x := by
  have he (z : ℤ) : paired P (R,R) z =
      ∑ v : Words P R, feature v.1 z * feature v.2 z := by
    rw [Fintype.sum_prod_type]
    simp only [paired,seed,← mul_sum,← sum_mul]
    rw [← sum_attach _ (fun S => feature S z)]
    rfl
  unfold batch
  simp_rw [he]
  exact Fintype.prod_sum _

theorem word_unit (hP : PrimePool P) (c : ι → ℤ) (u : ι → Words P R) (x : ℤ) :
    |word c u x| ≤ 1 := by
  rw [word,abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (feature_unit (sub_pool hP (mem_divs.mp (u i).1.2).1) _)).trans
      (feature_unit (sub_pool hP (mem_divs.mp (u i).2.2).1) _)

theorem word_per (c : ι → ℤ) (u : ι → Words P R) {M : ℕ}
    (h : ∀ i, modulus (u i).1 ∣ M ∧ modulus (u i).2 ∣ M) :
    Per M (word c u) := by
  have hf {S : Pool} (hd : modulus S ∣ M) : Per M (feature S) := by
    intro x y he
    exact prod_congr rfl fun p hp => digit_mod p _ _
      (he.of_dvd (Int.natCast_dvd_natCast.mpr ((dvd_modulus hp).trans hd)))
  intro x y he
  exact prod_congr rfl fun i _ => congrArg₂ (· * ·)
    (hf (h i).1 _ _ (he.add_right _)) (hf (h i).2 _ _ (he.add_right _))

theorem word_full (c : ι → ℤ) (u : ι → Words P R) :
    Per (modulus P) (word c u) :=
  word_per c u (fun i => ⟨prod_dvd_prod_of_subset _ _ _ (mem_divs.mp (u i).1.2).1,
    prod_dvd_prod_of_subset _ _ _ (mem_divs.mp (u i).2.2).1⟩)

theorem word_short (c : ι → ℤ) (u : ι → Words P R) :
    Per (period u) (word c u) := by
  apply word_per
  intro i
  have h : modulus (u i).1 * modulus (u i).2 ∣ period u := dvd_prod_of_mem _ (mem_univ i)
  exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩

theorem period_pos (hP : PrimePool P) (u : ι → Words P R) : 0 < period u :=
  prod_pos fun i _ => mul_pos (modulus_pos (sub_pool hP (mem_divs.mp (u i).1.2).1))
    (modulus_pos (sub_pool hP (mem_divs.mp (u i).2.2).1))

theorem period_le (u : ι → Words P R) : period u ≤ (R*R)^Fintype.card ι := by
  calc
    _ ≤ ∏ _i : ι, R*R := by
      apply prod_le_prod₀ (by intros;omega)
      exact fun i _ => Nat.mul_le_mul (mem_divs.mp (u i).1.2).2 (mem_divs.mp (u i).2.2).2
    _ = _ := by simp

theorem period_coprime (hW : ∀ p ∈ P, Nat.Coprime p W) (u : ι → Words P R) :
    (period u).Coprime W := by
  apply Nat.Coprime.prod_left
  intro i _
  apply Nat.Coprime.mul_left
  · exact Nat.Coprime.prod_left fun p hp => hW p ((mem_divs.mp (u i).1.2).1 hp)
  · exact Nat.Coprime.prod_left fun p hp => hW p ((mem_divs.mp (u i).2.2).1 hp)

def rim (R m W N : ℕ) : ℝ :=
  ((R:ℝ)^2)^m * (2 * ((R:ℝ)^2)^m * W / N)

theorem incomplete (hP : PrimePool P) (hW : ∀ p ∈ P, Nat.Coprime p W)
    (hi : (grid W a l r).Nonempty) (R : ℕ) (c : ι → ℤ) :
    |av (grid W a l r) (batch P c (fun _ => (R,R))) -
     cycle (modulus P) (batch P c (fun _ => (R,R)))| ≤
     rim R (Fintype.card ι) W (grid W a l r).card := by
  let I := grid W a l r
  let m := Fintype.card ι
  have hx (u : ι → Words P R) :
      |av I (word c u) - cycle (modulus P) (word c u)| ≤ 2 * ((R:ℝ)^2)^m * W / I.card := by
    have hm := period_pos hP u
    rw [cycle_same (modulus_pos hP) hm (word_full c u) (word_short c u)]
    refine (grid_period hm (period_coprime hW u) (word_unit hP _ _) (word_short _ _) hi).trans ?_
    have hc : (period u:ℝ) ≤ ((R:ℝ)^2)^m := by
      rw [sq]
      exact_mod_cast period_le u
    unfold I
    gcongr
  rw [show batch P c (fun _ => (R,R)) = (fun x => ∑ u : ι → Words P R, word c u x) by
    ext x; exact word_expand _ _ _ _]
  unfold cycle
  rw [av_sum,av_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun u _ => hx u)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq]
  have hcc : Fintype.card (ι → Words P R) ≤ (R*R)^Fintype.card ι := by
    simp only [Fintype.card_fun,Words,Fintype.card_prod,Fintype.card_coe]
    have h := divs_card hP R
    gcongr
  exact_mod_cast hcc

def J (P : Pool) (R : ℕ) (x : ℤ) : ℝ := (seed P R x)^2 / H P R
def weight (P : Pool) (R : ℕ) (x : ℤ) : ℝ := (1 + J P R x) / 2

theorem J_mean (hP : PrimePool P) (hW : ∀ p ∈ P, Nat.Coprime p W)
    (hi : (grid W a l r).Nonempty) (hR : 0 < R) (c : ι → ℤ) :
    |av (grid W a l r) (fun x => ∏ i, J P R (x+c i)) - 1| ≤
      rim R (Fintype.card ι) W (grid W a l r).card + (premium P c - 1) := by
  let m := Fintype.card ι
  let I := grid W a l r
  let t := fun _ : ι => (R,R)
  let f := batch P c t
  let E := cycle (modulus P) f
  have he : ideal P t = (H P R)^m := by simp [t,ideal,norm,m]
  have h1 : (fun x => ∏ i, J P R (x+c i)) = (fun x => f x * ((H P R)^m)⁻¹) := by
    ext x
    simp only [J,div_eq_mul_inv,f,batch,t,paired,sq,m]
    rw [prod_mul_distrib, prod_const,card_univ,inv_pow]
  have hh := one_le_pow₀ (H_one hP hR) (n := m)
  have hpos : 0 < (H P R)^m := by linarith
  have h2 : |E - (H P R)^m| ≤ (premium P c - 1) * (H P R)^m := by
    rw [← he]
    exact complete hP c t
  rw [h1,av_mul',← div_eq_mul_inv,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,
    div_le_iff₀ hpos,add_mul]
  apply (abs_sub_le _ E _).trans
  exact add_le_add ((incomplete hP hW hi R c).trans
    (le_mul_of_one_le_right (by unfold rim;positivity) hh)) h2

theorem weight_rough (R : ℕ) {x : ℤ} (hP : PrimePool P) (hr : 0 < R)
    (hx : ∀ p ∈ P, ¬(p:ℤ) ∣ x) : weight P R x = (1+H P R)/2 := by
  have hh := H_one hP hr
  rw [weight,J,seed_rough R hx,sq,mul_div_cancel_right₀ _ (by linarith : H P R ≠ 0)]

theorem weight_bound (hP : PrimePool P) (hr : 0 < R) (x : ℤ) :
    1 ≤ 2 * weight P R x ∧ weight P R x ≤ (R:ℝ)^2 := by
  have hh := H_one hP hr
  have h : 0 < H P R := by linarith
  have h1 : 0 ≤ J P R x := by unfold J;positivity
  have h2 : J P R x ≤ (R:ℝ)^2 := by
    unfold J
    exact (div_le_self (sq_nonneg _) hh).trans (sq_le_sq' (abs_le.mp
      (seed_size hP _ _)).1 (abs_le.mp (seed_size hP _ _)).2)
  have h3 : 1 ≤ (R:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
  unfold weight
  constructor <;> linarith

theorem weight_even (P : Pool) (R : ℕ) (x : ℤ) : weight P R (-x) = weight P R x := by
  rw [weight,J,seed_even]
  rfl

theorem weight_mean (hP : PrimePool P) (hW : ∀ p ∈ P, Nat.Coprime p W)
    (hi : (grid W a l r).Nonempty) (hR : 0 < R) (S : Finset ℤ) {ε : ℝ}
    (hb : ∀ T ⊆ S, rim R T.card W (grid W a l r).card +
      (premium P (fun i : ↥T => (i:ℤ)) - 1) ≤ ε) :
    |av (grid W a l r) (fun x => ∏ c ∈ S, weight P R (x+c)) - 1| ≤ ε := by
  have hexp (x : ℤ) : ∏ c ∈ S, weight P R (x+c) =
      av S.powerset (fun T => ∏ c ∈ T, J P R (x+c)) := by
    unfold weight
    rw [prod_div_distrib,prod_const,prod_one_add,av_apply,card_powerset]
    push_cast
    rfl
  have hs : S.powerset.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  simp_rw [hexp]
  rw [av_comm,← av_const hs 1,← av_sub]
  refine av_abs_le.trans (le_trans ?_ (av_const hs _).le)
  apply av_mono
  intro T ht
  have hh := J_mean hP hW hi hR (fun i : ↥T => (i:ℤ))
  rw [Fintype.card_coe] at hh
  have he (x : ℤ) : ∏ i : ↥T, J P R (x+i) = ∏ c ∈ T, J P R (x+c) :=
    prod_attach T (fun c => J P R (x+c))
  simp_rw [he] at hh
  exact hh.trans (hb T (mem_powerset.mp ht))

end
end AdjacentPair.Walk.Selberg
