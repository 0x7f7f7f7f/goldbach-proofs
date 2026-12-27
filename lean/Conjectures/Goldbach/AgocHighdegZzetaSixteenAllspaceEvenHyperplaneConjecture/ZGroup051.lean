import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup042
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup050

-- SPDX-License-Identifier: Apache-2.0

section
-- Inside
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Placement
noncomputable section

open NumberField Project High
variable {n H h B j k m T : ℕ} [Fintype (Γ n)] {e : ConeIndex}
  {z x y r c : O} {ε δ a b C L Y : ℝ} {S : Finset ℕ}
  {q : Cluster m z ε δ a C T h S} {i : Vertex}
open Seven (fiberFourier)
variable {v : Γ n} {w : Dual (Γ n) → ℝ} {F : Γ n → ℂ}

lemma placed_inner (hx : x ∈ coneCell h e) (hj : h+2*j ≤ n)
    (hu : ht y + k*(B:ℝ) ≤ j) :
    Inner n B k (gridMap n (x-origin e h j)+gridMap n y) := by
  intro t ht
  have hi : CMGold.ht y ≤ j := (le_add_of_nonneg_right (by positivity)).trans hu
  have ht' : CMGold.ht (y+t) ≤ j := (ht_add_le _ _).trans ((add_le_add le_rfl ht).trans hu)
  rw [add_assoc,← map_add,← map_add,lift_grid (place_point hx hj ht'),
    ← map_add,lift_grid (place_point hx hj hi),add_assoc]

lemma shifted_band {Δ : AddSubgroup O}
    (hv : Aux.Band (gridMap n) Δ b L (fun ξ => (w ξ:ℂ)))
    (hx : through w F v ≠ 0) :
    ∃ t ∈ Δ, ht t ≤ b ∧ F (v-gridMap n t) ≠ 0 := by
  obtain ⟨ι,s,c,y,_,hy,he⟩ := hv
  rw [through,Aux.Band.shift y he] at hx
  obtain ⟨t,ht,hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨y t,(hy t ht).1,(hy t ht).2,right_ne_zero_of_mul hh⟩

lemma supported_inner (hj : h+2*j ≤ n)
    (hv : Aux.Band (gridMap n) q.lattice b L (fun ξ => (w ξ:ℂ)))
    (hb : b+k*(B:ℝ) ≤ j)
    (hx : through w (datum q n j i) v ≠ 0) :
    Inner n B k v ∧ lift v + origin q.n h j ∈ q.lattice := by
  obtain ⟨y,hy,hb',hh⟩ := shifted_band hv hx
  obtain ⟨x,hx',hL,hv',hp⟩ := datum_hit hj hh
  have hy' : ht y + k*(B:ℝ) ≤ j := (add_le_add hb' le_rfl).trans hb
  have he : ht y ≤ j := (le_add_of_nonneg_right (by positivity)).trans hy'
  rw [sub_eq_iff_eq_add.mp hv']
  refine ⟨placed_inner hx' hj hy',?_⟩
  rw [← map_add,lift_grid (place_point hx' hj he),add_right_comm,sub_add_cancel]
  exact q.lattice.add_mem hL hy

lemma no_small {P : Ideal O}
    (h : Located n h j B k q.n (site z q.b₀ i) a C (8*T) δ Y)
    (hv : datum q n j i v ≠ 0) (hp : Prime P)
    (hl : (P.absNorm:ℝ) < (a*(8*T))^8) : lift v+base q j i ∉ P := by
  obtain ⟨_,_,_,_,hs⟩ := datum_hit h.spacings hv
  have hc := h.balanced v (show ht (0:O) ≤ k*(B:ℝ) by rw [ht_zero]; positivity)
  rw [sub_zero] at hc
  exact prime_large hs hp (Nat.cast_lt.mp (hl.trans_le
    (balanced_norm hc h.lower.le h.upper.le h.parameter.le).1))

end
end Sixteen.Front.Placement

end

section
-- Bonferroni
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}

def signs (k : ℕ) (d : Row) : ℝ := if d.card ≤ k then (-1)^d.card else 0

def upper (k : ℕ) (A : Row) := blend A (signs k) hit
def average (k : ℕ) (A : Row) := selMean A (upper k A)
def centered (k : ℕ) (A B : Row) := upper k A B - average k A

lemma upper_sub (k : ℕ) (h : B ⊆ A) :
    upper k A B = ∑ d ∈ B.powerset, signs k d := by
  rw [upper,blend]
  have he : A.powerset.filter (fun d => d ⊆ B) = B.powerset := by
    ext d
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun he => ⟨he.trans h,he⟩⟩
  rw [← he,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [hit_eq,hitAll]
  by_cases hd : d ⊆ B
  · simp [hd]; exact fun x hx hn => (hn (hd hx)).elim
  simp [hd,show ¬ ∀ p ∈ d, p ∈ B from fun hf => hd (fun _ hp => hf _ hp)]

lemma upper_empty (k : ℕ) (A : Row) : upper k A ∅ = 1 := by
  rw [upper_sub k (empty_subset _)]
  simp [signs]

lemma upper_succ (k : ℕ) (h : B ⊆ A) (hh : B.card = l+1) :
    upper k A B = (-1)^k*(l.choose k : ℝ) := by
  rw [upper_sub k h]
  have hx (d : Row) (hd : d ∈ B.powerset) :
      signs k d = ∑ i ∈ range (k+1), if d ∈ B.powersetCard i then (-1:ℝ)^i else 0 := by
    simp only [mem_powersetCard,mem_powerset.mp hd,true_and,sum_ite_eq,mem_range,
      Nat.lt_succ_iff,signs]
  rw [sum_congr rfl hx,sum_comm]
  have hy (i : ℕ) (_ : i ∈ range (k+1)) :
      (∑ d ∈ B.powerset, if d ∈ B.powersetCard i then (-1:ℝ)^i else 0) =
      (-1:ℝ)^i*((l+1).choose i:ℝ) := by
    have hh' : B.powerset.filter (· ∈ B.powersetCard i) = B.powersetCard i := by
      ext d
      simp only [mem_filter,mem_powerset,mem_powersetCard]
      exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
    rw [← sum_filter,hh',sum_const,nsmul_eq_mul,card_powersetCard,hh,mul_comm]
  rw [sum_congr rfl hy]
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=l) (m:=k))

end
end Sixteen.Front.Strip

end

section
-- BonfPrice
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}

lemma upper_nonneg (hk : Even k) (hs : B ⊆ A) : 0 ≤ upper k A B := by
  rcases h : B.card with _|l
  · rw [card_eq_zero.mp h,upper_empty]; exact zero_le_one
  rw [upper_succ _ hs h,hk.neg_one_pow]
  positivity

lemma upper_small (hs : B ⊆ A) (hl : B.card ≤ l) : |upper k A B| ≤ (1+(l:ℝ))^k := by
  rcases h : B.card with _|j
  · rw [card_eq_zero.mp h,upper_empty,abs_one]
    exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [upper_succ _ hs h,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ j.choose k)]
  refine (show (j.choose k:ℝ) ≤ (j:ℝ)^k by exact_mod_cast Nat.choose_le_pow j k).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j ≤ 1+l by omega)) k

lemma upper_binomial (hs : B ⊆ A) : |upper k A B| ≤ (2:ℝ)^B.card := by
  rcases h : B.card with _|j
  · rw [card_eq_zero.mp h,upper_empty,abs_one,pow_zero]
  rw [upper_succ _ hs h,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ j.choose k)]
  exact_mod_cast (Nat.choose_le_two_pow j k).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

lemma upper_gap (hs : B ⊆ A) :
    |upper k A B - (if B = ∅ then 1 else 0)| ≤ (4:ℝ)^B.card/2^k := by
  by_cases h : B = ∅
  · rw [h,upper_empty,ite_eq_left rfl,sub_self,abs_zero]; positivity
  rw [ite_eq_right h,sub_zero]
  rcases le_or_gt k B.card with he|he
  · rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul (upper_binomial hs) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]; norm_num
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (fun (he : B.card = 0) => h (card_eq_zero.mp he : B = ∅))
  rw [upper_succ _ hs hj,Nat.choose_eq_zero_of_lt (by omega : j < k),Nat.cast_zero,
    mul_zero,abs_zero]
  positivity

lemma mean_four (hA : RangeInfo A L) :
    selMean A (fun B => 4^B.card) ≤ L^6 := by
  have he := selMean_local A (fun _ => 4) (fun _ => 1)
  have hh : selMean A (fun B => (4:ℝ)^B.card) =
      ∏ p ∈ A, (1+3*prob p) := by
    refine (Eq.trans ?_ he).trans (prod_congr rfl fun p _ => ?_)
    · refine sum_congr rfl fun B hB => congrArg (selLaw A B * ·) ?_
      dsimp only
      rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hB),
        prod_const,prod_const_one,mul_one]
    unfold prob; ring
  rw [hh]
  have hl : 0 < L := by linarith only [hA.two]
  refine (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (mul_nonneg (by norm_num) (prob_nn p)))
    (fun p _ => show 1+3*prob p ≤ exp (3*prob p) by
      rw [add_comm]; exact add_one_le_exp _)).trans ?_
  rw [← exp_sum,← mul_sum,← exp_log hl,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [hA.reciprocal]

end
end Sixteen.Front.Strip

end

section
-- BonfMean
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}

lemma void_mass (A : Row) :
    selMean A (fun B => if B = ∅ then 1 else 0) = primeDensity A := by
  simp [selMean,mul_ite,selLaw,primeDensity]

lemma mean_gap (hA : RangeInfo A L) (k : ℕ) :
    |average k A-primeDensity A| ≤ L^6/2^k := by
  rw [average,← void_mass,selMean,selMean,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (div_le_div_of_nonneg_right (mean_four hA) (by positivity : (0:ℝ) ≤ 2^k)))
  rw [selMean,sum_div]
  refine sum_le_sum fun B hB => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (selLaw_nonneg hA.prime B),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (upper_gap (mem_powerset.mp hB)) (selLaw_nonneg hA.prime B)

lemma upper_price (hA : RangeInfo A L) (k : ℕ) :
    variance A (upper k A) ≤ L^6 := by
  refine le_trans ?_ (mean_four hA)
  refine sum_le_sum fun B hB => mul_le_mul_of_nonneg_left ?_ (selLaw_nonneg hA.prime B)
  refine (sq_le_sq.mpr ((upper_binomial (k:=k) (mem_powerset.mp hB)).trans
    (le_abs_self (2^B.card:ℝ)))).trans_eq ?_
  dsimp only
  rw [pow_right_comm]; norm_num

lemma mean_small (hA : RangeInfo A L) (k : ℕ) :
    |average k A| ≤ L^6 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mean_four hA))
  refine sum_le_sum fun B hB => ?_
  rw [abs_mul,abs_of_nonneg (selLaw_nonneg hA.prime B)]
  exact mul_le_mul_of_nonneg_left ((upper_binomial (mem_powerset.mp hB)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (selLaw_nonneg hA.prime B)

lemma center_zero (A : Row) (k : ℕ) : selMean A (centered k A) = 0 := by
  have h : (∑ B ∈ A.powerset, selLaw A B) = 1 := by simpa [selMean] using selMean_one A
  rw [selMean]
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,h,one_mul]
  exact sub_self _

lemma center_price (hA : RangeInfo A L) (k : ℕ) :
    variance A (centered k A) ≤ L^67 := by
  have h : (∑ B ∈ A.powerset, selLaw A B) = 1 := by simpa [selMean] using selMean_one A
  have he : variance A (centered k A) = variance A (upper k A) - (average k A)^2 := by
    have hx : ∀ B, selLaw A B * (centered k A B)^2 =
        selLaw A B*(upper k A B)^2 - (selLaw A B*upper k A B)*(2*average k A)
         + selLaw A B*(average k A)^2 := by intro B; unfold centered; ring
    simp only [variance,selMean,hx,sum_add_distrib,sum_sub_distrib,← sum_mul,h,one_mul]
    unfold average selMean
    ring
  rw [he]
  exact (sub_le_self _ (sq_nonneg _)).trans ((upper_price hA k).trans
    (pow_le_pow_right₀ (by linarith only [hA.two]) (by decide)))

end
end Sixteen.Front.Strip

end

section
-- BonfTest
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}

lemma center_test (hA : RangeInfo A L)
    (hI : 1 ≤ I) (hh : ∀ p ∈ A, Ideal.absNorm p ≤ I) (k : ℕ) :
    Centered A (I^k) L (centered k A) := by
  have hl : 1 ≤ L := by linarith only [hA.two]
  have hs : 1 ≤ L^64-L^6 := by
    have h₁ : (1:ℝ) ≤ L^6 := one_le_pow₀ hl
    have h₂ : L^7 ≤ L^64 := pow_le_pow_right₀ hl (by decide)
    rw [show (7:ℕ) = 6+1 by decide,pow_succ] at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hA.two (zero_le_one.trans h₁)]
  have hb : Band A (I^k) (L^64-L^6) (signs k) := by
    constructor
    · intro d _
      refine le_trans (b:=1) ?_ (one_le_mul_of_one_le_of_one_le hs
        (one_le_pow₀ (by norm_num)))
      unfold signs; split <;> simp [abs_pow]
    intro d hd he
    have he' : d.card ≤ k := le_of_not_gt (fun h => he (ite_eq_right (not_le.mpr h)))
    refine le_trans ?_ (Nat.pow_le_pow_right hI he')
    rw [← prod_const,normD]
    exact prod_le_prod fun p hp => hh _ (mem_powerset.mp hd hp)
  have hD : 1 ≤ I^k := one_le_pow₀ hI
  have hp := HitPoly.sub_const (hit_iff (f:=upper k A) |>.mpr ⟨_,hb,rfl⟩)
    hD (by norm_num) (mean_small hA k)
  rw [sub_add_cancel] at hp
  exact ⟨hD,center_zero A k,center_price hA k,hp⟩

lemma gap_average (hA : RangeInfo A L) (hs : B ⊆ A)
    (hm : ∀ p ∈ A, prob p ≤ M) (k : ℕ) :
    |average k A - average k B| ≤ 2*(L^6/2^k) + (A \ B).card*M := by
  have hp := hA.subset hs
  have hb := (primeDensity_pos hp.prime).le
  have hd := Fourth.density_bound hp.prime
  have hD := hA.subset (sdiff_subset : A \ B ⊆ A)
  have he : primeDensity (A \ B)*primeDensity B = primeDensity A := by
    rw [primeDensity,primeDensity,primeDensity,← prod_union sdiff_disjoint,sdiff_union_of_subset hs]
  have h₀ : primeDensity A ≤ primeDensity B := he.symm.trans_le (mul_le_of_le_one_left hb
    (Fourth.density_bound hD.prime))
  have h₂ : primeDensity B - primeDensity A ≤ (A \ B).card*M := by
    have h₁ : ∑ p ∈ A \ B, 1/(Ideal.absNorm p:ℝ) ≤ (A \ B).card*M := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun p h => hm _ (mem_sdiff.mp h).1
    have h₃ := primeDensity_union_bound hD.prime
    have h₄ := mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ ∑ p ∈ A \ B, 1/(Ideal.absNorm p:ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₃ hb,h₁,he,h₄]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (mean_gap hA k)).1,(abs_le.mp (mean_gap hA k)).2,
    (abs_le.mp (mean_gap hp k)).1,(abs_le.mp (mean_gap hp k)).2,h₂,h₀]

end
end Sixteen.Front.Strip

end

section
-- TrimPrice
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}

lemma hit_price {d : Finset (Ideal O)} (hd : d ⊆ A) :
    (selMean A fun B => if d ⊆ B then 1 else 0) =
      ∏ P ∈ d, 1 / (Ideal.absNorm P:ℝ) := by
  let f (_ : Ideal O) := (1:ℝ)
  let g (P : Ideal O) := if P ∈ d then (0:ℝ) else 1
  have h (B : Finset (Ideal O)) : (if d ⊆ B then (1:ℝ) else 0) =
      ∏ P ∈ A, if P ∈ B then f P else g P := by
    split
    · rename_i hB
      refine (prod_eq_one fun P _ => ?_).symm
      by_cases hp : P ∈ d
      · simp [hB hp, f]
      · simp [hp,g,f]
    · rename_i hB
      obtain ⟨P,hP,hP'⟩ := not_subset.mp hB
      exact (prod_eq_zero (hd hP) (by simp [hP,hP',g])).symm
  simp_rw [h]
  rw [selMean_local, ← inter_eq_right.mpr hd, ← prod_ite_mem]
  refine prod_congr rfl fun P _ => ?_
  by_cases hP : P ∈ d <;> simp [f,g,hP]

lemma price_formula (A : Row) (k : ℕ) :
    average k A = ∑ d ∈ A.powerset, signs k d * ∏ p ∈ d, prob p := by
  rw [average,selMean]
  have hh (B : Row) (hB : B ∈ A.powerset) :
      upper k A B = ∑ d ∈ A.powerset, signs k d * (if d ⊆ B then 1 else 0) := by
    rw [upper_sub k (mem_powerset.mp hB)]
    have he : A.powerset.filter (fun d => d ⊆ B) = B.powerset := by
      ext d
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun he => ⟨he.trans (mem_powerset.mp hB),he⟩⟩
    rw [← he,sum_filter]
    simp [mul_ite]
  simp_rw [sum_congr rfl (fun B hB => congrArg (selLaw A B * ·) (hh B hB)),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  unfold prob
  rw [← hit_price (mem_powerset.mp hd),selMean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

lemma price_volume (ha : RangeInfo A L) :
    ∑ d ∈ A.powerset, (∏ p ∈ d, prob p) ≤ L^2 := by
  rw [← prod_one_add]
  have hl : 0 < L := by linarith only [ha.two]
  refine (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (prob_nn p))
    (fun p _ => show 1+prob p ≤ exp (prob p) by
      rw [add_comm]; exact add_one_le_exp _)).trans ?_
  rw [← exp_sum,← exp_log hl,← exp_nat_mul,exp_le_exp]
  push_cast
  exact ha.reciprocal

lemma price_insert (ha : RangeInfo A L) {p : Ideal O} (hp : p ∉ A) (k : ℕ) :
    |average k (insert p A) - average k A| ≤ prob p * L^2 := by
  rw [price_formula,price_formula,sum_powerset_insert hp,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (price_volume ha) (prob_nn _)))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hn : p ∉ d := fun h => hp (mem_powerset.mp hd h)
  rw [prod_insert hn,abs_mul,abs_of_nonneg (mul_nonneg (prob_nn _)
    (prod_nonneg (fun i _ => prob_nn i)))]
  apply mul_le_of_le_one_left (mul_nonneg (prob_nn _) (prod_nonneg (fun i _ => prob_nn i)))
  unfold signs
  split <;> simp [abs_pow]

end
end Sixteen.Front.Strip

end

section
-- TrimGap
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}

lemma price_gap (ha : RangeInfo A L) (hs : B ⊆ A) (hm : ∀ p ∈ A, prob p ≤ M) (k : ℕ) :
    |average k A - average k B| ≤ L^2 * ((A \ B).card*M) := by
  suffices ∀ d : Row, d ⊆ A \ B →
      |average k (d ∪ B) - average k B| ≤ L^2 * (d.card*M) by
    simpa only [sdiff_union_of_subset hs] using this _ (Subset.refl _)
  intro d
  induction d using Finset.induction_on with
  | empty => simp
  | @insert p d hn ih =>
    intro h
    have hu := insert_subset_iff.mp h
    have h₁ := mem_sdiff.mp hu.1
    have h₂ := ha.subset (union_subset (hu.2.trans sdiff_subset) hs)
    have h₃ : p ∉ d ∪ B := by simp [hn,h₁.2]
    rw [insert_union,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    apply (abs_sub_le _ (average k (d ∪ B)) _).trans
    linarith only [price_insert h₂ h₃ k,ih hu.2,
      mul_le_mul_of_nonneg_right (hm _ h₁.1) (sq_nonneg L)]

end
end Sixteen.Front.Strip

end

section
-- StripOmit
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve
variable {A J d B : Row} {L M D R X Y : ℝ} {k l j h I : ℕ}
variable {n : ℕ} [Fintype (Γ n)] {x c : O} {f g : Γ n → ℂ} {Z : ℝ}

lemma upper_bound (h : Few A n c j) (x : Γ n) (k : ℕ) :
    |upper k A (divisors A (lift x+c))| ≤ (1+(j:ℝ))^k :=
  upper_small (filter_subset _ _) (h x)

lemma centered_bound (ha : RangeInfo A L) (h : Few A n c j) (x : Γ n) (k : ℕ) (J : Row) :
    |tiled A J (centered k A) c x| ≤ (1+(j:ℝ))^k + L^6 := by
  rw [tiled,weight,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (avoid_abs _ _)).trans ?_
  exact (abs_sub _ _).trans (add_le_add (upper_bound h x k) (mean_small ha k))

lemma price_removal (ha : RangeInfo A L) (hs : B ⊆ A)
    (hj : Few A n c j) (v : Γ n) (k : ℕ) :
    |upper k A (divisors A (lift v+c)) - upper k B (divisors B (lift v+c))| ≤
      2*(1+(j:ℝ))^k * ∑ p ∈ A \ B, factorAbs (divisors A (lift v+c)) p := by
  by_cases he : divisors A (lift v+c) = divisors B (lift v+c)
  · rw [upper_sub k (show divisors A (lift v+c) ⊆ A from filter_subset _ _),upper_sub k (show divisors B (lift v+c) ⊆ B from filter_subset _ _),he,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => factor_nn _ _))
  have h₁ : divisors B (lift v+c) ⊆ divisors A (lift v+c) := filter_subset_filter _ hs
  have h₂ := not_subset.mp (fun h => he (Subset.antisymm h h₁))
  obtain ⟨p,hp,hp'⟩ := h₂
  obtain ⟨hpA,hP⟩ := mem_filter.mp hp
  have hs' := mem_sdiff.mpr (show p ∈ A ∧ p ∉ B from ⟨hpA,fun h => hp' (mem_filter.mpr ⟨h,hP⟩)⟩)
  have hh : 1 ≤ factorAbs (divisors A (lift v+c)) p := by
    have h₃ : (2:ℝ) ≤ Ideal.absNorm p := by exact_mod_cast two_le_absNorm_of_prime (ha.prime _ hpA)
    rw [factorAbs,point,ite_eq_left hp,prob]
    linarith only [one_div_le_one_div_of_le (by norm_num) h₃,
      le_abs_self (1-1/(Ideal.absNorm p:ℝ))]
  refine (abs_sub _ _).trans ((add_le_add (upper_bound hj v k)
    (upper_bound (hj.subset hs) v k)).trans ?_)
  rw [← two_mul]
  exact le_mul_of_one_le_right (by positivity) (hh.trans
    (single_le_sum (f:=factorAbs _) (fun _ _ => factor_nn _ _) hs'))

def lossRate (j k : ℕ) (L M : ℝ) :=
  2*(1+(j:ℝ))^k * (48*M) + (L^2*M)

lemma centering_cost (ha : RangeInfo A L) (hs : B ⊆ A) (hm : ∀ p ∈ A, prob p ≤ M)
    (hr : Rare A n c) (hj : Few A n c j) (J : Row) (k : ℕ) :
    (∑ x : Γ n, |tiled A J (centered k A) c x - tiled B J (centered k B) c x|) ≤
      Fintype.card (Γ n) * lossRate j k L ((A \ B).card*M) := by
  have he := price_gap ha hs hm k
  have hh := mul_le_mul_of_nonneg_left (hr.total hm B)
    (by positivity : 0 ≤ 2*(1+(j:ℝ))^k)
  refine le_trans (b:=∑ x : Γ n, (2*(1+(j:ℝ))^k *
    (∑ p ∈ A \ B, factorAbs (divisors A (lift x+c)) p) +
    (L^2*((A \ B).card*M)))) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [tiled,tiled,weight,weight,← mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (avoid_abs _ _)).trans ?_
    rw [centered,centered,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (price_removal ha hs hj x k) he)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum]
  unfold lossRate
  linarith only [hh]

end
end Sixteen.Front.Strip

end

section
-- StripCost
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open Project Sieve Matrix
open scoped Matrix.Norms.L2Operator
variable {A J : Row} {n H B D N k M s q l j I a W : ℕ} [Fintype (Γ n)]
  {L ε m R Z C D' η R₁ R₂ E₁ E₂ u r δ t : ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ}
  {α : V → O} {β : E → O} {c : O} {f g : Γ n → ℂ}

def limit (j a : ℕ) (L : ℝ) := (1+(j:ℝ))^a + L^6

def cost (V E : Type) [Fintype V] [Fintype E] (n W : ℕ) (r L : ℝ) (s k q : ℕ)
    (ε m t : ℝ) (l : ℕ) (a j : ℕ) :=
  (64*W/n + ratio (Fintype.card V) (Fintype.card E) r L s k q ε m t) * limit j a L +
   lossRate j a L ((Fintype.card (V × E):ℝ)^2*l*m)

lemma loss_mono (h : R ≤ m) : lossRate j a L R ≤ lossRate j a L m := by
  unfold lossRate
  gcongr

set_option maxHeartbeats 500000 in
theorem screen [Nonempty V] [Nonempty E]
    (hr : Regime n A J (I^a) (2*(s+1)) k H B M L ε m)
    (hq : 1 ≤ q) (hd : Function.Injective (offsets α β c))
    (hx : ∀ x y, nrm (offsets α β c y - offsets α β c x) ≤ 2^l)
    (hI : 1 ≤ I) (hi : ∀ p ∈ A, Ideal.absNorm p ≤ I)
    (hp : Compression P u) (hh : Compression Q r)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2)
    (hw : ∀ v i, CMGold.ht (α v+β i) ≤ W)
    (hsize : ∀ p ∈ A, Ideal.absNorm p < H^8) (hj : Few A n c j)
    (hf : Bounded f Z) (hg : Bounded g Z)
    (hC : 0 ≤ C) (hD : 0 < D') (hR : (limit j a L)^2 ≤ C*D')
    (hf' : Captured P (onGrid n β) f η R₁) (hg' : Captured Q (onGrid n α) g η R₂) :
    ‖form (tiled A J (centered a A) c) f g‖ ≤
      (δ/2+D'+C*η)*(sqVol f+sqVol g)+C*(R₁+R₂) +
      Fintype.card (Γ n) * cost V E n W r L s k q ε m t l a j * Z^2 := by
  let b := offsets α β c
  have hs := screened_sub A b
  have hq' := hr.subset hs
  have hx' := center_test hq'.large hI (fun p h => hi p (hs h)) a
  have h₁ := hq'.control (R:=limit j a L) hq (screened_clear hr.large.prime b)
    hx' hp hh hδ ht hc hw (fun x => centered_bound hq'.large (hj.subset hs) x a J)
    hf hg hC hD hR hf' hg'
  have h₂ := centering_cost hr.large hs hr.floor (hr.rare hsize c) hj J a
  have h₃ := loss_mono (j:=j) (a:=a) (L:=L)
    (mul_le_mul_of_nonneg_right (show (↑(A \ screened A b).card:ℝ) ≤
      (Fintype.card (V × E):ℝ)^2*l by exact_mod_cast screened_cost hr.large.prime hd hx) hr.age)
  have hx'' := h₂.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
  have he := (norm_sub_norm_le _ _).trans ((form_diff hf hg).trans
    (mul_le_mul_of_nonneg_left hx'' (sq_nonneg _)))
  refine (sub_le_iff_le_add'.mp he).trans ((add_le_add_left h₁ _).trans_eq ?_)
  unfold cost
  ring

end
end Sixteen.Front.Strip

end

section
-- StripLocal
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Strip
noncomputable section

open CMGold Project
variable {n N T W b k B : ℕ} [Fintype (Γ n)] [Fintype (Γ N)] [Fintype (Γ T)]
  {z : O} {a d η R E Z L τ C : ℝ} {D U : Batch}
  {F H : Γ n → ℂ} {u : Oˣ}
  {P : Matrix (Γ N) (Γ N) ℂ}
variable {Q : Matrix (Γ T) (Γ T) ℂ} {R₁ R₂ E₁ E₂ : ℝ}
open Sieve
variable {A J : Row} {H₀ M I a' s q l j : ℕ}
  {ε m r u₀ δ t D' K' : ℝ} {a₀ : Row → ℝ} {c : O}

set_option maxHeartbeats 600000 in
theorem local_estimate (hr : Regime n A J (I^a') (2*(s+1)) k H₀ B M L ε m)
    (hz : z ≠ 0) (hτ : 18*log (1+geoConst K*((T:ℝ)+N)) ≤ τ)
    (hl : (geoConst K * (4*W))^8 ≤ 2^l)
    (hq : 1 ≤ q) (hI : 1 ≤ I) (hi : ∀ p ∈ A, Ideal.absNorm p ≤ I)
    (hp : Compression P u₀) (hh : Compression Q r)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hc : (Fintype.card (Γ N):ℝ)*t + u₀*L^67 ≤ δ^2)
    (hsize : ∀ p ∈ A, Ideal.absNorm p < H₀^8) (hj : Few A n c j)
    (hC : 0 ≤ C) (hD : 0 < D') (hη : 0 ≤ η) (hR : (limit j a' L)^2 ≤ C*D')
    (hf : Routed F W z P τ η R₁ E₁ Z) (hh' : Routed H W z Q τ η R₂ E₂ Z)
    (hK : 0 ≤ K') (hbudget : (δ/2+D'+C*η)*(E₁+E₂)+C*(R₁+R₂) +
      Fintype.card (Γ n) * cost (Γ T) (Γ N) n (2*W) r L s k q ε m t l a' j * Z^2 ≤ K') :
    ‖form (tiled A J (centered a' A) c) F H‖ ≤ K' := by
  refine hf.compare hh' hτ hK ?_
  intro f h x y hxy hx hy hbf hbh hef heh
  have he := screen hr hq (ray_injective hz hxy c) (ray_nrm hy.1 hx.1 hl c) hI hi hp hh
    hδ ht hc (ray_sum hy.1 hx.1) hsize hj hbf hbh hC hD hR hx.2 hy.2
  exact he.trans ((add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add hef heh) (by positivity : 0 ≤ δ/2+D'+C*η)) _) _).trans
      hbudget)

end
end Sixteen.Front.Strip

end

section
-- Channels
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}

def channel (a : ι → ℝ) (φ : Dual G → ι → ℝ) (P : G → ℂ) (i : ι) :=
  through (fun ξ => a i * φ ξ i) P

def collected (a : ι → ℝ) (φ : Dual G → ι → ℝ) (P : G → ℂ) :=
  pool (fun ξ => localValue a (φ ξ)) P

lemma collected_eq (a : ι → ℝ) (φ : Dual G → ι → ℝ) (P : G → ℂ) :
    ∑ x, (star (P x) * ∑ i, channel a φ P i x).re = collected a φ P := by
  simp only [collected, pool, localValue, mul_sum, Complex.re_sum, sum_mul]
  rw [sum_comm,expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.re_sum,paired_parseval,Complex.re_expect]
  refine expect_congr rfl fun ξ _ => ?_
  rw [channel,through_eq,Complex.star_def,mul_left_comm,mul_comm (conj _),
    Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_sq_real]

lemma collected_gram {b : ι → ι → ℝ} (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ ξ i, 0 ≤ φ ξ i) (hφ : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hc : 0 ≤ C) (hd : ∀ i, (a i)^2 * b i i ≤ C * a i) (P : G → ℂ) :
    ∑ x, gramValue b (fun i => channel a φ P i x) ≤ C * collected a φ P := by
  rw [gram_parseval _ (channel a φ P), collected,pool,mul_expect]
  simp_rw [channel,through_eq]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc]
  exact gram_jensen hb hs ha (hp ξ) (hφ ξ) hc hd _

lemma collected_sq (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hp : ∀ ξ i, 0 ≤ φ ξ i) (hφ : ∀ ξ, ∑ i, φ ξ i ≤ 1) (P : G → ℂ) :
    (∑ i, sqVol (channel a φ P i)) ≤ collected a φ P := by
  simp_rw [sqVol,← fiber_fourier_parseval,channel,through_eq]
  rw [← expect_sum_comm]
  exact expect_le_expect fun ξ _ => weighted_square ha ha' (hp ξ) (hφ ξ) _

lemma collected_nonneg (ha : ∀ i, 0 ≤ a i) (hp : ∀ ξ i, 0 ≤ φ ξ i)
    (P : G → ℂ) : 0 ≤ collected a φ P :=
  expect_nonneg fun ξ _ => mul_nonneg (localValue_nonneg ha (hp ξ)) (sq_nonneg _)


end
end Sixteen.Front.Synthesis

end

section
-- Exposure
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}

def shield (J : Row) (c : O) (x : Γ n) := Project.avoid J (lift x + c)
def covariance (A : Row) (D : ι → ℕ) (i j : ι) := selCov A (D i) (D j)
def response (A : Row) (D : ι → ℕ) (c : O) (f : ι → Γ n → ℂ) (x : Γ n) :=
  ∑ i, (selWeight A (D i) (divisors A (lift x + c)):ℂ) * f i x

def energy (X : G → ℝ) (u : G → ℂ) := ∑ x, X x * ‖u x‖^2
def debit (b : ι → ι → ℝ) (X : G → ℝ) (f : ι → G → ℂ) :=
  ∑ x, X x * gramValue b (fun i => f i x)

lemma unroll (J A : Row) (D : ι → ℕ) (c : O) (f : ι → Γ n → ℂ) :
    energy (shield J c) (response A D c f) =
      debit (covariance A D) (shield J c) f +
        ∑ i, ∑ j, (form (tiled A J (selCentered A (D i) (D j)) c) (f i) (f j)).re := by
  unfold energy debit response form
  simp_rw [Complex.re_sum]
  simp_rw [gram_expand (b := covariance A D)]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  rfl

lemma bills (J A : Row) (D : ι → ℕ) (c : O) (f : ι → Γ n → ℂ)
    (h : ∀ i j, ‖form (tiled A J (selCentered A (D i) (D j)) c) (f i) (f j)‖ ≤ L) :
    energy (shield J c) (response A D c f) ≤
      debit (covariance A D) (shield J c) f + (Fintype.card ι:ℝ)^2 * L := by
  rw [unroll]
  refine add_le_add le_rfl ?_
  refine le_trans (b := ∑ _ : ι, ∑ _ : ι, L) ?_ (le_of_eq (by simp; ring))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (Complex.re_le_norm _).trans (h i j)


end
end Sixteen.Front.Synthesis

end

section
-- Defect
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}

def clean (A : Row) (c : O) (p : Γ n → ℂ) :=
  ∀ x, p x ≠ 0 → ∀ P ∈ A, lift x + c ∉ P

lemma shield_nonneg (J : Row) (c : O) (x : Γ n) : 0 ≤ shield J c x := by
  rcases (divisors J (lift x+c)).card.eq_zero_or_pos with he|he
  · rw [shield,avoid_nohit he]; exact zero_le_one
  · rw [shield,avoid_hit he]

lemma clean.exact (hp : clean (A ∪ J) c p) (ha : ∀ P ∈ A, Prime P) (hD : ∀ i, 1 ≤ D i)
    (f : ι → Γ n → ℂ) {x : Γ n} (hx : p x ≠ 0) :
    shield J c x = 1 ∧ response A D c f x = ∑ i, f i x := by
  constructor
  · refine prod_eq_one fun P hP => ?_
    simp [hp x hx P (mem_union_right _ hP)]
  · refine sum_congr rfl fun i _ => ?_
    have hd : Disjoint A (divisors A (lift x+c)) :=
      disjoint_left.mpr fun P hP h => hp x hx P (mem_union_left _ hP) (mem_filter.mp h).2
    rw [selWeight_prime ha (hD i) hd,Complex.ofReal_one,one_mul]

lemma expand (W Q : ℂ) (ρ : ℝ) :
    ‖W - (ρ:ℂ) * Q‖^2 =
      ‖W‖^2 - 2*ρ*(star Q * W).re + ρ^2 * ‖Q‖^2 := by
  simp only [← norm_sq_real,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def defect (J A : Row) (D : ι → ℕ) (c : O) (a : ι → ℝ)
    (ψ : Dual (Γ n) → ι → ℝ) (p : Γ n → ℂ) (ρ : ℝ) :=
  energy (shield J c) (fun x => response A D c (channel a ψ p) x - (ρ:ℂ) * p x)

lemma defect_nonneg (J A : Row) (D : ι → ℕ) (c : O) (a : ι → ℝ)
    (ψ : Dual (Γ n) → ι → ℝ) (p : Γ n → ℂ) (ρ : ℝ) :
    0 ≤ defect J A D c a ψ p ρ :=
  sum_nonneg fun x _ => mul_nonneg (shield_nonneg _ _ _) (sq_nonneg _)

lemma clean.defect_eq (hp : clean (A ∪ J) c p) (ha : ∀ P ∈ A, Prime P)
    (hD : ∀ i, 1 ≤ D i) (a : ι → ℝ) (ψ : Dual (Γ n) → ι → ℝ) (ρ : ℝ) :
    defect J A D c a ψ p ρ = energy (shield J c) (response A D c (channel a ψ p))
      - 2*ρ*collected a ψ p + ρ^2 * sqVol p := by
  rw [defect,energy,energy,← collected_eq,sqVol,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  obtain ⟨hw,hr⟩ := hp.exact ha hD (channel a ψ p) hx
  rw [hr,hw,one_mul,one_mul,expand]


end
end Sixteen.Front.Synthesis

end

section
-- Debit
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}

lemma debit_eq (b : ι → ι → ℝ) (X : G → ℝ) (f : ι → G → ℂ) :
    debit b X f = ∑ i, ∑ j, b i j * (form X (f i) (f j)).re := by
  simp only [debit,gramValue,form,Complex.re_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (star _),Complex.mul_re (X x:ℂ),Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_left_comm]

lemma debit_cmp {b : ι → ι → ℝ} {X Y : G → ℝ} {f g : ι → G → ℂ}
    (hv : 0 ≤ V) (hb : ∀ i j, |b i j| ≤ V)
    (h : ∀ i j, |(form X (f i) (f j)).re - ρ * (form Y (g i) (g j)).re| ≤ L) :
    debit b X f ≤ ρ * debit b Y g + (Fintype.card ι:ℝ)^2 * V * L := by
  rw [← sub_le_iff_le_add',debit_eq,debit_eq,mul_sum,← sum_sub_distrib]
  refine le_trans (b := ∑ _ : ι, ∑ _ : ι, V * L) ?_ (le_of_eq (by simp; ring))
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm ρ,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hb _ _) (h _ _) (abs_nonneg _) hv

lemma debit_mono {b : ι → ι → ℝ} (hb : RealGram b) {X Y : G → ℝ} (h : ∀ x, X x ≤ Y x)
    (f : ι → G → ℂ) :
    debit b X f ≤ debit b Y f :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hb.complex _)

lemma debit_id (b : ι → ι → ℝ) (f : ι → G → ℂ) :
    debit b (fun _ => 1) f = ∑ x, gramValue b (fun i => f i x) := by
  simp [debit]

lemma shield_upper (hk : Even k) (hj : Disjoint J₀ J₁) (c : O) (x : Γ n) :
    shield (J₀ ∪ J₁) c x ≤ tiled J₁ J₀ (Strip.upper k J₁) c x := by
  rw [shield,Project.avoid,prod_union hj,tiled,weight]
  refine mul_le_mul_of_nonneg_left ?_ (shield_nonneg J₀ c x)
  change Project.avoid J₁ _ ≤ _
  rcases (divisors J₁ (lift x+c)).card.eq_zero_or_pos with he|he
  · rw [avoid_nohit he,card_eq_zero.mp he,Strip.upper_empty]
  · rw [avoid_hit he]
    exact Strip.upper_nonneg hk (filter_subset _ _)

lemma form_omit (J₀ J₁ : Row) (c : O) (k : ℕ) (f g : Γ n → ℂ) :
    form (tiled J₁ J₀ (Strip.centered k J₁) c) f g =
    form (tiled J₁ J₀ (Strip.upper k J₁) c) f g -
      (Strip.average k J₁:ℂ) * form (shield J₀ c) f g := by
  simp only [form,mul_sum,← sum_sub_distrib,shield,tiled,weight,Strip.centered,
    Complex.ofReal_sub,Complex.ofReal_mul]
  exact sum_congr rfl fun x _ => by ring


end
end Sixteen.Front.Synthesis

end

section
-- Debits
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}

lemma form_near {X : G → ℝ} {f g u v : G → ℂ} (hx : ∀ x, |X x| ≤ 1) (hd : 0 < δ)
    (hg : sqVol g ≤ R) (hu : sqVol u ≤ R)
    (hf : sqVol (f-u) ≤ δ^2*R) (hv : sqVol (g-v) ≤ δ^2*R) :
    |(form X f g).re - (form X u v).re| ≤ 4 * δ * R := by
  have he : (1:ℝ)^2 ≤ δ⁻¹*δ := by rw [inv_mul_cancel₀ hd.ne',one_pow]
  have bound {p q : G → ℂ} (hp : sqVol p ≤ δ^2*R) (hq : sqVol q ≤ R) :
      ‖form X p q‖ ≤ 2*δ*R := by
    refine (form_price p q hx (inv_nonneg.mpr hd.le) hd he).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hd.le))
      (mul_le_mul_of_nonneg_left hq hd.le)).trans_eq (by field_simp; ring)
  rw [← Complex.sub_re,form_split X f g u v,add_assoc,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [form_swap X u (g-v)]
  exact (add_le_add (bound hf hg) (bound hv hu)).trans_eq (by ring)

lemma debit_near {X : G → ℝ} {f g : ι → G → ℂ} {b : ι → ι → ℝ}
    (hx : ∀ x, |X x| ≤ 1) (hd : 0 < δ) (hv : 0 ≤ V) (hb : ∀ i j, |b i j| ≤ V)
    (hf : ∀ i, sqVol (f i) ≤ R) (hg : ∀ i, sqVol (g i) ≤ R)
    (he : ∀ i, sqVol (f i-g i) ≤ δ^2*R) :
    debit b X f ≤ debit b X g + (Fintype.card ι:ℝ)^2 * V * (4*δ*R) := by
  have hh := debit_cmp (ρ:=1) hv hb (fun i j =>
    (show |(form X (f i) (f j)).re - 1 * (form X (g i) (g j)).re| ≤ 4*δ*R by
      rw [one_mul]; exact form_near hx hd (hf j) (hg i) (he i) (he j)))
  rwa [one_mul] at hh

lemma debit_strip {b : ι → ι → ℝ} (hb : RealGram b) (hv : 0 ≤ V)
    (hm : ∀ i j, |b i j| ≤ V) (hk : Even k) (hj : Disjoint J₀ J₁)
    (h : ∀ i j, ‖form (tiled J₁ J₀ (Strip.centered k J₁) c) (f i) (f j)‖ ≤ L) :
    debit b (shield (J₀ ∪ J₁) c) f ≤
      Strip.average k J₁ * debit b (shield J₀ c) f + (Fintype.card ι:ℝ)^2*V*L := by
  refine (debit_mono hb (shield_upper hk hj c) f).trans (debit_cmp hv hm (fun i j => ?_))
  have hi := (Complex.abs_re_le_norm _).trans (h i j)
  rwa [form_omit,Complex.sub_re,Complex.mul_re (↑(Strip.average k J₁)),
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hi


end
end Sixteen.Front.Synthesis

end

section
-- Combined
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}

def debits (ι : Type) [Fintype ι] (V δ R L U α ρ : ℝ) :=
  (Fintype.card ι:ℝ)^2*V * ((4*δ*R + L) + α * (U + ρ*(4*δ*R)))

set_option maxHeartbeats 600000 in
lemma total_debit {b : ι → ι → ℝ} (hb : RealGram b) (hv : 0 ≤ V)
    (hm : ∀ i j, |b i j| ≤ V) (hk : Even k) (hj : Disjoint J₀ J₁)
    (ha : 0 ≤ Strip.average k J₁) (hρ : 0 ≤ ρ) (hd : 0 < δ)
    (hf : ∀ i, sqVol (f i) ≤ R) (hg : ∀ i, sqVol (g i) ≤ R)
    (he : ∀ i, sqVol (f i-g i) ≤ δ^2*R)
    (h : ∀ i j, ‖form (tiled J₁ J₀ (Strip.centered k J₁) c) (g i) (g j)‖ ≤ L)
    (Z : Γ n → ℝ) (hz : ∀ x, Z x ≤ 1)
    (ht : ∀ i j, |(form (shield J₀ c) (g i) (g j)).re -
      ρ * (form Z (g i) (g j)).re| ≤ U) :
    debit b (shield (J₀ ∪ J₁) c) f ≤
      Strip.average k J₁ * ρ * (∑ x, gramValue b (fun i => f i x)) +
        debits ι V δ R L U (Strip.average k J₁) ρ := by
  have h₁ := debit_near (X:=shield (J₀ ∪ J₁) c) (fun x => avoid_abs _ _) hd hv hm hf hg he
  have h₂ := debit_strip hb hv hm hk hj h
  have h₃ := debit_cmp hv hm ht
  have he' (i) : sqVol (g i-f i) ≤ δ^2*R := by
    simpa only [sqVol,Pi.sub_apply, norm_sub_rev (g i _)] using he i
  have h₄ := debit_near (X:=fun _ => 1) (fun x => by simp) hd hv hm hg hf he'
  have h₅ := debit_mono hb hz g
  rw [debit_id b f] at h₄
  unfold debits
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left (h₅.trans h₄) (mul_nonneg ha hρ)]


end
end Sixteen.Front.Synthesis

end

section
-- Saturated
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Synthesis
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}

lemma entry {b : ι → ι → ℝ} (hb : RealGram b) (hs : ∀ i j,b i j = b j i)
    (hd : ∀ i, b i i ≤ V) (i j) : |b i j| ≤ V := by
  have h₁ := hb.off hs i j 1 1
  have h₂ := hb.off hs i j 1 (-1)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hd i,hd j]

lemma cap {b : ι → ι → ℝ} (hb : RealGram b) (hs : ∀ i j,b i j = b j i)
    (_hc : 0 ≤ C) (hL : 0 < L) (hl : ∀ i, L ≤ a i)
    (hd : ∀ i, a i * b i i ≤ C) (i j) : |b i j| ≤ C / L := by
  refine entry hb hs (fun u => ?_) i j
  rw [le_div_iff₀ hL,mul_comm]
  have hu : 0 ≤ b u u := by
    linarith only [hb.off hs u u 1 0]
  exact (mul_le_mul_of_nonneg_right (hl u) hu).trans (hd u)

structure Masks (a : ι → ℝ) (ψ : Dual G → ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ a i
  top : ∀ i, a i ≤ 1
  nonneg : ∀ ξ i, 0 ≤ ψ ξ i
  partition : ∀ ξ, ∑ i, ψ ξ i ≤ 1

structure Calibration (A J₀ J₁ : Row) (D : ι → ℕ) (a : ι → ℝ)
    (k : ℕ) (C ρ V : ℝ) : Prop where
  prime : ∀ P ∈ A, Prime P
  levels : ∀ i, 1 ≤ D i
  even : Even k
  disjoint : Disjoint J₀ J₁
  upper : 0 ≤ Strip.average k J₁
  small : 0 ≤ ρ
  nonnegative : 0 ≤ C
  price : ∀ i, a i * covariance A D i i ≤ C
  cap : 0 ≤ V
  bound : ∀ i j, |covariance A D i j| ≤ V

structure Tests (A J₀ J₁ : Row) (D : ι → ℕ) (c : O) (f : ι → Γ n → ℂ)
    (k : ℕ) (ρ R δ L U E : ℝ) : Prop where
  accuracy : 0 < δ
  size : ∀ i, sqVol (f i) ≤ R
  large : ∀ i j, ‖form (tiled A (J₀ ∪ J₁) (selCentered A (D i) (D j)) c) (f i) (f j)‖ ≤ E
  rest : ∃ (g : ι → Γ n → ℂ) (Z : Γ n → ℝ), (∀ i, sqVol (g i) ≤ R) ∧
    (∀ i, sqVol (f i-g i) ≤ δ^2*R) ∧ (∀ x, Z x ≤ 1) ∧
    (∀ i j, ‖form (tiled J₁ J₀ (Strip.centered k J₁) c) (g i) (g j)‖ ≤ L) ∧
    ∀ i j, |(form (shield J₀ c) (g i) (g j)).re - ρ * (form Z (g i) (g j)).re| ≤ U

def price (J₁ : Row) (k : ℕ) (ρ C : ℝ) := Strip.average k J₁ * ρ * C

def errors (ι : Type) [Fintype ι] (J₁ : Row) (k : ℕ) (ρ V R δ L U E : ℝ) :=
  debits ι V δ R L U (Strip.average k J₁) ρ + (Fintype.card ι:ℝ)^2 * E

variable {E L' : ℝ}
theorem Tests.upper (h : Tests A J₀ J₁ D c (channel a ψ p) k ρ R δ L U E)
    (hd : Calibration A J₀ J₁ D a k C ρ V) (hm : Masks a ψ) :
    energy (shield (J₀ ∪ J₁) c) (response A D c (channel a ψ p)) ≤
      price J₁ k ρ C * collected a ψ p + errors ι J₁ k ρ V R δ L U E := by
  obtain ⟨g,Z,hg,he,hz,h₁,h₂⟩ := h.rest
  have hb : RealGram (covariance A D) := selCov_gram hd.prime _
  have h₃ := total_debit hb hd.cap hd.bound hd.even hd.disjoint hd.upper hd.small
    h.accuracy h.size hg he h₁ Z hz h₂
  have h₄ := collected_gram hb (fun _ _ => selCov_symm _ _ _) hm.pos hm.nonneg
    hm.partition hd.nonnegative (fun i => by
      rw [sq,mul_assoc,mul_comm C]; exact mul_le_mul_of_nonneg_left (hd.price i) (hm.pos i)) p
  refine (bills _ _ _ _ _ h.large).trans ?_
  unfold price errors
  rw [mul_assoc _ C,← add_assoc]
  exact add_le_add (h₃.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₄ (mul_nonneg hd.upper hd.small)) le_rfl)) le_rfl

theorem Tests.saturation (h : Tests A J₀ J₁ D c (channel a ψ p) k ρ R δ L U E)
    (hd : Calibration A J₀ J₁ D a k C ρ V) (hm : Masks a ψ)
    (hp : clean (A ∪ (J₀ ∪ J₁)) c p) (hC : price J₁ k ρ C ≤ L')
    (ν : ℝ) :
    defect (J₀ ∪ J₁) A D c a ψ p ν + (2*ν - L') * collected a ψ p ≤
      ν^2 * sqVol p + errors ι J₁ k ρ V R δ L U E := by
  rw [hp.defect_eq hd.prime hd.levels]
  linarith only [h.upper hd hm,
    mul_le_mul_of_nonneg_right hC (collected_nonneg hm.pos hm.nonneg p)]


end
end Sixteen.Front.Synthesis

end
