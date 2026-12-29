import Mathlib

namespace WA
noncomputable section
open PowerSeries Finset

abbrev K := PowerSeries ℝ
def cut (m : ℕ) := Ideal.Quotient.mk (Ideal.span {(X : K)^(m+1)})
def euler (P : K) := PowerSeries.mk (fun n : ℕ => (n : ℝ) * PowerSeries.coeff n P)
def palette (m : ℕ) := (Icc 1 m).filter fun d => ¬ 3 ∣ d
def base (L : ℕ → ℕ) (d r : ℕ) : K :=
  C ((-1 : ℝ) ^ (d*(r-1)) * (L d : ℝ)) * X ^ (d*r)
def marks (m : ℕ) (L : ℕ → ℕ) (s r : ℕ) : K :=
  ∑ d ∈ palette m, base L d r * C (((d*r : ℕ) : ℝ)^s)
def pointed (m : ℕ) (L : ℕ → ℕ) (s : ℕ) : K :=
  ∑ r ∈ Icc 1 m, C (1 / (r : ℝ)) * marks m L s r

end
end WA

namespace WA
noncomputable section
open PowerSeries Finset

lemma euler_as_derivative (P : K) : euler P = derivative P * X := by
  ext n
  rw [euler,coeff_mk]
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [← pow_one (X : K),coeff_mul_X_pow,coeff_derivative,Nat.cast_succ,mul_comm]

lemma euler_C_mul_X_pow (r : ℝ) (n : ℕ) :
    euler (C r * X ^ n) = (C r * X ^ n) * C (n : ℝ) := by
  ext i
  rw [euler,coeff_mk,coeff_mul_C,coeff_C_mul,coeff_X_pow]
  by_cases h : i = n
  · rw [h,mul_comm]
  · simp [h]

lemma euler_mul (P Q : K) : euler (P * Q) = euler P * Q + P * euler Q := by
  rw [euler_as_derivative,euler_as_derivative,euler_as_derivative,derivative.leibniz,
    smul_eq_mul,smul_eq_mul]
  ring

lemma euler_sum {α : Type} (S : Finset α) (f : α → K) :
    euler (∑ i ∈ S, f i) = ∑ i ∈ S, euler (f i) := by
  simp only [euler_as_derivative,map_sum,Finset.sum_mul]

lemma euler_prod {α : Type} [DecidableEq α] (S : Finset α) (f : α → K) :
    euler (∏ i ∈ S, f i) = ∑ i ∈ S, euler (f i) * ∏ j ∈ S.erase i, f j := by
  induction S using Finset.induction_on with
  | empty => simp [euler_as_derivative]
  | @insert a S ha ih =>
    rw [prod_insert ha, euler_mul,ih,sum_insert ha,erase_insert ha, Finset.mul_sum]
    congr 1
    refine sum_congr rfl ?_
    intro b hb
    have h : a ≠ b := fun e => ha (e.symm ▸ hb)
    rw [Finset.erase_insert_of_ne h, Finset.prod_insert (by simp [ha])]
    ring

end
end WA

namespace WA
noncomputable section
open PowerSeries Finset

private lemma cut_iff {m : ℕ} {P Q : K} :
    cut m P = cut m Q ↔ ∀ i ≤ m, coeff i P = coeff i Q := by
  unfold cut
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

private lemma cut_diff {m : ℕ} {P Q : K} (h : cut m P = cut m Q) :
    cut m (euler P) = cut m (euler Q) := by
  apply cut_iff.mpr
  intro i hi
  rw [euler,euler,coeff_mk,coeff_mk,cut_iff.mp h i hi]

private lemma diff_inv (P : K) : euler P⁻¹ = -(P⁻¹)^2 * euler P := by
  rw [euler_as_derivative,euler_as_derivative,derivative_inv',mul_assoc]

private lemma diff_pow (P : K) (n : ℕ) :
    euler (P^n) = C (n : ℝ) * P^(n-1) * euler P := by
  rw [euler_as_derivative,euler_as_derivative,derivative_pow,map_natCast,mul_assoc]

private lemma diff_C (r : ℝ) : euler (C r) = 0 := by
  simp [euler_as_derivative]

private lemma cut_is_one {m : ℕ} {P : K}
    (h0 : constantCoeff P = 1) (he : cut m (euler P) = 0) : cut m P = 1 := by
  rw [← map_zero (cut m)] at he
  rw [← map_one (cut m)]
  apply cut_iff.mpr
  intro i hi
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff,h0]
  | succ i =>
    have h := cut_iff.mp he (i+1) hi
    rw [euler,coeff_mk,map_zero] at h
    rw [PowerSeries.coeff_one]
    simpa using (mul_eq_zero.mp h).resolve_left (by positivity)

private lemma cut_unique {m : ℕ} {T P H : K} (ht : constantCoeff T = 1)
    (hp : constantCoeff P = 1)
    (et : cut m (euler T) = cut m (H*T))
    (ep : cut m (euler P) = cut m (H*P)) :
    cut m T = cut m P := by
  have hu := PowerSeries.inv_mul_cancel P (by rw [hp];exact one_ne_zero)
  have hu' : cut m P⁻¹ * cut m P = 1 := by rw [← map_mul,hu,map_one]
  have eq : cut m (T * P⁻¹) = 1 := by
    apply cut_is_one
    · rw [map_mul,PowerSeries.constantCoeff_inv,ht,hp,inv_one,one_mul]
    · simp only [euler_mul,diff_inv,map_add,map_mul,et,ep,map_neg,map_pow]
      calc
        _ = (1 - cut m P⁻¹ * cut m P) * (cut m H * cut m T * cut m P⁻¹) := by ring
        _ = 0 := by rw [hu',sub_self,zero_mul]
  rw [map_mul] at eq
  calc
    cut m T = cut m T * (cut m P⁻¹ * cut m P) := by rw [hu',mul_one]
    _ = cut m P := by rw [← mul_assoc,eq,one_mul]

private lemma diff_pointed (m : ℕ) (L : ℕ → ℕ) :
    euler (pointed m L 1) = pointed m L 2 := by
  unfold pointed
  rw [euler_sum]
  apply sum_congr rfl
  intro r _
  rw [euler_mul,diff_C,zero_mul,zero_add]
  congr 1
  unfold marks
  rw [euler_sum]
  apply sum_congr rfl
  intro d _
  rw [euler_mul,diff_C,mul_zero,add_zero,base,euler_C_mul_X_pow,pow_one,map_pow,sq]
  ring

private def locU (d : ℕ) : K := C ((-1 : ℝ)^d) * X^d
private def locD (L : ℕ → ℕ) (d : ℕ) : K :=
  C ((L d : ℝ) * d) * X^d * (1 - locU d)⁻¹
private def fac (L : ℕ → ℕ) (d : ℕ) : K :=
  if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d)

private lemma constant_fac (L : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    constantCoeff (fac L d) = 1 := by
  unfold fac
  split <;> simp [PowerSeries.constantCoeff_inv,zero_pow hd.ne']

private lemma eigen_pow {P H : K} (h : euler P = H * P) (n : ℕ) :
    euler (P^n) = C (n : ℝ) * H * P^n := by
  cases n with
  | zero => simp [euler_as_derivative]
  | succ n =>
    rw [diff_pow,h,Nat.add_sub_cancel, pow_succ]
    ring

private lemma local_equation (L : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    euler (fac L d) = locD L d * fac L d := by
  have hx : euler (X^d) = C (d:ℝ) * X^d := by
    simpa only [map_one,one_mul,mul_comm] using euler_C_mul_X_pow 1 d
  have hplus : euler (1 + X^d) = C (d:ℝ) * X^d := by
    rw [← hx,euler_as_derivative,euler_as_derivative,map_add,derivative_one,zero_add]
  have hminus : euler (1 - X^d) = -(C (d:ℝ) * X^d) := by
    rw [← hx,euler_as_derivative,euler_as_derivative,map_sub,derivative_one,zero_sub,neg_mul]
  unfold fac locD locU
  split
  next ho =>
    have he := (Nat.odd_iff.mpr ho).neg_one_pow (α := ℝ)
    have unit : (1 + X^d : K)⁻¹ * (1 + X^d) = 1 :=
      PowerSeries.inv_mul_cancel _ (by simp [zero_pow hd.ne'])
    have diff : euler (1 + X^d) = (C (d:ℝ) * X^d * (1 + X^d)⁻¹) * (1 + X^d) := by
      rw [hplus,mul_assoc,unit,mul_one]
    rw [he,map_neg,map_one,neg_one_mul,sub_neg_eq_add,eigen_pow diff,map_mul]
    ring
  next he =>
    have h : Even d := Nat.even_iff.mpr (by omega)
    have diff : euler ((1 - X^d)⁻¹) =
        (C (d:ℝ) * X^d * (1 - X^d)⁻¹) * ((1 - X^d)⁻¹) := by
      rw [diff_inv,hminus]
      ring
    rw [h.neg_one_pow,map_one,one_mul,eigen_pow diff,map_mul]
    ring

private lemma product_equation (m : ℕ) (L : ℕ → ℕ) :
    let F := ∏ d ∈ palette m, fac L d
    constantCoeff F = 1 ∧ euler F * F⁻¹ = ∑ d ∈ palette m, locD L d := by
  intro F
  have h0 : constantCoeff F = 1 := by
    unfold F
    rw [map_prod]
    exact Finset.prod_eq_one fun d hd => constant_fac L (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hu := PowerSeries.mul_inv_cancel F (by rw [h0];exact one_ne_zero)
  refine ⟨h0,?_⟩
  unfold F
  rw [euler_prod,Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  have pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [local_equation L pos,mul_assoc (locD L d) (fac L d),Finset.mul_prod_erase _ _ hd,
    mul_assoc,hu,mul_one]

private lemma truncate_geometric (m d : ℕ) (hd : 0 < d) (a : ℝ) :
    cut m (C a * X^d * (1 - locU d)⁻¹) =
    cut m (C a * X^d * ∑ i ∈ range m, (locU d)^i) := by
  let H : K := C a * X^d
  let R := locU d
  let S := ∑ i ∈ range m, R^i
  have hu : (1 - R) * (1 - R)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [R,locU,zero_pow hd.ne'])
  have hp : cut m (H * R^m) = 0 := by
    rw [cut,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    have hm : m+1 ≤ d + d*m := by nlinarith
    have hdiv : (X : K)^(m+1) ∣ (X : K)^(d+d*m) := pow_dvd_pow _ hm
    unfold H R locU
    rw [mul_pow]
    have e : C a * X^d * (C ((-1:ℝ)^d)^m * (X^d)^m) =
        (C a * C ((-1:ℝ)^d)^m) * X^(d+d*m) := by
      rw [pow_add,pow_mul]
      ring
    rw [e]
    exact dvd_mul_of_dvd_right hdiv _
  have eq : S * (1 - R) = 1 - R^m := geom_sum_mul_neg R m
  have hq : cut m (H*S*(1-R)) = cut m H := by
    rw [mul_assoc,eq,mul_sub,mul_one,map_sub,hp,sub_zero]
  change cut m (H * (1-R)⁻¹) = cut m (H*S)
  calc
    _ = cut m (H*S*(1-R)) * cut m (1-R)⁻¹ := by rw [hq,map_mul]
    _ = _ := by rw [← map_mul,mul_assoc _ (1-R),hu,mul_one]

private lemma geometric_terms (L : ℕ → ℕ) (d i : ℕ) :
    (C (1 / ((i+1:ℕ) : ℝ)) * (base L d (i+1) * C (((d*(i+1):ℕ):ℝ)^1))) =
      C ((L d : ℝ) * d) * X^d * (locU d)^i := by
  have hs : 1 / ((i+1:ℕ) : ℝ) * ((-1:ℝ)^(d*i) * L d) * (((d*(i+1):ℕ):ℝ)) =
      ((L d : ℝ) * d) * ((-1:ℝ)^d)^i := by
    rw [Nat.cast_mul, pow_mul]
    field_simp
  unfold base locU
  rw [Nat.add_sub_cancel,pow_one,mul_pow]
  calc
    _ = C (1 / ((i+1:ℕ) : ℝ) * ((-1:ℝ)^(d*i) * L d) * (((d*(i+1):ℕ):ℝ))) *
          X^(d*(i+1)) := by simp only [map_mul];ring
    _ = _ := by rw [hs,map_mul,map_pow,pow_mul,pow_succ];ring

private lemma point_one (m : ℕ) (L : ℕ → ℕ) :
    cut m (∑ d ∈ palette m, locD L d) = cut m (pointed m L 1) := by
  unfold pointed marks
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Icc 1 m), map_sum,map_sum]
  apply sum_congr rfl
  intro d hd
  have pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [locD, truncate_geometric m d pos,Finset.mul_sum]
  congr 1
  refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_range.mpr (by omega)
  · intro i _
    exact Nat.add_sub_cancel i 1
  · intro i hi
    exact Nat.sub_add_cancel (mem_Icc.mp hi).1
  · intro i _
    exact (geometric_terms L d i).symm
lemma recurrence (m w g : ℕ) (L : ℕ → ℕ) (_hm : 0 < m)
    (T : ℕ → Bool → K)
    (hc : constantCoeff (T 0 false) = 1)
    (h0 : cut m (euler (T 0 false)) =
      cut m (C (w : ℝ) * pointed m L 1 * T 0 false))
    (ht : cut m (T 0 true) = cut m (T 0 false + pointed m L 1 * T 0 true))
    (hs : ∀ h op, cut m (T (h+1) op) = cut m (pointed m L 2 * T h op)) :
    let X := (PowerSeries.X : PowerSeries ℝ)
    let F := ∏ d ∈ Finset.Icc 1 m, if 3 ∣ d then 1 else
      if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d)
    let D := euler F * F⁻¹
    let B := euler D
    PowerSeries.coeff m (T g false) = PowerSeries.coeff m (B ^ g * F ^ w) ∧
    PowerSeries.coeff m (T g true) = PowerSeries.coeff m (B ^ g * F ^ w * (1 - D)⁻¹) := by
  intro X F D B
  have hf : F = ∏ d ∈ palette m, fac L d := by
    unfold F X palette
    rw [Finset.prod_filter]
    apply prod_congr rfl
    intro d _
    by_cases h : 3 ∣ d <;> simp [h,fac]
  have hf0 : constantCoeff F = 1 := by rw [hf]; exact (product_equation m L).1
  have hd : cut m D = cut m (pointed m L 1) := by
    unfold D
    rw [hf,(product_equation m L).2,point_one]
  have hb : cut m B = cut m (pointed m L 2) := by
    unfold B
    rw [cut_diff hd,diff_pointed]
  have hu := PowerSeries.inv_mul_cancel F (by rw [hf0];exact one_ne_zero)
  have hF : euler F = D * F := by unfold D; rw [mul_assoc,hu,mul_one]
  have hf' : cut m (T 0 false) = cut m (F^w) := by
    apply cut_unique hc (by rw [map_pow,hf0,one_pow]) h0
    rw [eigen_pow hF]
    simp only [map_mul,hd]
  have hd0 : constantCoeff D = 0 := by
    unfold D
    rw [map_mul,← coeff_zero_eq_constantCoeff,euler,coeff_mk,Nat.cast_zero,zero_mul,zero_mul]
  have hu' : cut m (1-D) * cut m (1-D)⁻¹ = 1 := by
    rw [← map_mul,PowerSeries.mul_inv_cancel _ (by simp [hd0]),map_one]
  have ht' : cut m (T 0 true) = cut m (F^w * (1-D)⁻¹) := by
    rw [map_add,map_mul,hf',← hd] at ht
    have hmul : cut m (T 0 true) * cut m (1-D) = cut m (F^w) := by
      rw [map_sub,map_one,mul_sub,mul_one,mul_comm (cut m (T 0 true))]
      exact sub_eq_of_eq_add ht
    rw [map_mul,← hmul,mul_assoc,hu',mul_one]
  have hall (n : ℕ) (op : Bool) : cut m (T n op) = cut m (B^n * T 0 op) := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih => rw [hs, map_mul,← hb,ih, pow_succ' B n, mul_assoc,← map_mul]
  constructor
  · apply cut_iff.mp _ m le_rfl
    rw [hall, map_mul,hf',map_mul]
  · apply cut_iff.mp _ m le_rfl
    rw [hall,map_mul,ht',mul_assoc,← map_mul]

end
end WA

namespace WA
noncomputable section
open PowerSeries Finset

lemma cutoff_mul (m : ℕ) (f g : ℕ → K)
    (hf : ∀ n, (X : K)^n ∣ f n) (hg : ∀ n, (X : K)^n ∣ g n) :
    cut m (∑ k ∈ range (m+1), ∑ r ∈ Icc 1 k, f r * g (k-r)) =
    cut m ((∑ r ∈ Icc 1 m, f r) * ∑ j ∈ range (m+1), g j) := by

  have nil (r j : ℕ) (h : m < r+j) : cut m (f r * g j) = 0 := by
    rw [cut, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    apply dvd_trans (pow_dvd_pow _ h)
    rw [pow_add]
    exact mul_dvd_mul (hf r) (hg j)
  simp only [Finset.sum_mul, Finset.mul_sum,map_sum]
  trans ∑ k ∈ range (m+1), ∑ r ∈ Icc 1 m,
    if r ≤ k then cut m (f r * g (k-r)) else 0
  · apply sum_congr rfl
    intro k hk
    have he : (Icc 1 m).filter (fun r => r ≤ k) = Icc 1 k := by
      ext r
      simp only [mem_filter,mem_Icc]
      have := mem_range.mp hk
      omega
    rw [← sum_filter,he]
  rw [sum_comm, sum_comm (s := range (m+1))]
  apply sum_congr rfl
  intro r hr
  rw [← sum_filter]
  refine sum_bij_ne_zero (fun k _ _ => k-r) ?_ ?_ ?_ ?_
  · intro k hk _
    have := mem_range.mp (mem_filter.mp hk).1
    exact mem_range.mpr (by omega)
  · intro k hk _ l hl _ he
    have := (mem_filter.mp hk).2
    have := (mem_filter.mp hl).2
    omega
  · intro j _ hj
    have h : r+j ≤ m := le_of_not_gt fun h => hj (nil r j h)
    exact ⟨j+r,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,
      by simpa only [Nat.add_sub_cancel] using hj, Nat.add_sub_cancel j r⟩
  · exact fun _ _ _ => rfl

end
end WA

namespace WA
noncomputable section
open Finset Equiv Equiv.Perm

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def orb (σ : Perm α) (x : α) : Finset α := by
  classical
  exact univ.filter fun y => ∃ z : ℤ, (σ ^ z) x = y

def cycles (σ : Perm α) := univ.image (orb σ)

variable {σ : Perm α} {S : Finset α} {x y : α}

omit [DecidableEq α] in
lemma mem_orb : y ∈ orb σ x ↔ σ.SameCycle x y := by
  classical
  simp [orb, SameCycle]

omit [DecidableEq α] in
lemma self_mem_orb (σ : Perm α) (x : α) : x ∈ orb σ x :=
  mem_orb.mpr (.refl _ _)

lemma mem_cycles : S ∈ cycles σ ↔ ∃ x, orb σ x = S := by simp [cycles]

lemma orb_mem_cycles (σ : Perm α) (x : α) : orb σ x ∈ cycles σ := mem_cycles.mpr ⟨x,rfl⟩

omit [DecidableEq α] in
lemma orb_eq (h : y ∈ orb σ x) : orb σ y = orb σ x := by
  replace h := mem_orb.mp h
  ext z
  rw [mem_orb, mem_orb]
  exact ⟨fun e => h.trans e, fun e => h.symm.trans e⟩

lemma orb_eq_of_mem (hS : S ∈ cycles σ) (h : x ∈ S) : orb σ x = S := by
  obtain ⟨y, rfl⟩ := mem_cycles.mp hS
  exact orb_eq h

lemma cycle_pos (h : S ∈ cycles σ) : 0 < S.card := by
  obtain ⟨x, rfl⟩ := mem_cycles.mp h
  exact Finset.card_pos.mpr ⟨_, self_mem_orb σ x⟩

lemma cycle_invariant (h : S ∈ cycles σ) (x : α) : σ x ∈ S ↔ x ∈ S := by
  obtain ⟨y, rfl⟩ := mem_cycles.mp h
  rw [mem_orb, mem_orb, sameCycle_apply_right]

lemma cycles_disjoint (σ : Perm α) :
    (↑(cycles σ) : Set (Finset α)).PairwiseDisjoint (fun c => c) := by
  rw [Finset.pairwiseDisjoint_iff]
  rintro c hc d hd ⟨x,hx⟩
  rw [← orb_eq_of_mem hc (mem_inter.mp hx).1, ← orb_eq_of_mem hd (mem_inter.mp hx).2]

lemma cycles_cover (σ : Perm α) : (cycles σ).biUnion (fun c => c) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_biUnion.mpr ⟨_, orb_mem_cycles σ x, self_mem_orb σ x⟩

lemma cycles_size (σ : Perm α) : ∑ c ∈ cycles σ, c.card = Fintype.card α := by
  rw [← Finset.card_biUnion (cycles_disjoint σ), cycles_cover, card_univ]

lemma cycles_sum (σ : Perm α) (f : α → ℕ) : ∑ c ∈ cycles σ, ∑ i ∈ c, f i = ∑ i, f i := by
  rw [← Finset.sum_biUnion (cycles_disjoint σ), cycles_cover]

lemma cycles_card_le (σ : Perm α) : (cycles σ).card ≤ Fintype.card α := by
  simpa only [card_univ, cycles] using card_image_le (s := (univ : Finset α)) (f := orb σ)

omit [DecidableEq α] in
lemma const_orb {A : Type} {d : α → A} (h : ∀ x, d (σ x) = d x)
    (hy : y ∈ orb σ x) : d y = d x := by
  obtain ⟨n,rfl⟩ := (mem_orb.mp hy).exists_nat_pow_eq
  clear hy
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]

omit [DecidableEq α] [DecidableEq β] in
lemma orb_embed (e : α ↪ β) {τ : Perm β} (h : ∀ x, τ (e x) = e (σ x)) (x : α) :
    orb τ (e x) = (orb σ x).map e := by
  have hp (n : ℕ) : (τ ^ n) (e x) = e ((σ ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, h]
  ext y
  rw [mem_map, mem_orb]
  constructor
  · intro hy
    obtain ⟨n,rfl⟩ := hy.exists_nat_pow_eq
    exact ⟨_, mem_orb.mpr ((SameCycle.refl σ x).pow_right (n := n)), (hp n).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨n,rfl⟩ := (mem_orb.mp hz).exists_nat_pow_eq
    rw [← hp]
    exact (SameCycle.refl τ (e x)).pow_right

end
end WA

namespace WA
noncomputable section
open Finset Equiv

variable {m k : ℕ}
def charge (d : Fin k → Fin m) (c : Finset (Fin k)) := ∑ i ∈ c, ((d i).val + 1)
def color (d : Fin k → Fin m) (c : Finset (Fin k)) := charge d c / c.card
def typed (m : ℕ) (σ : Perm (Fin k)) := univ.filter fun d : Fin k → Fin m =>
  (∀ i, ¬ 3 ∣ ((d i).val + 1)) ∧ ∀ i, d (σ i) = d i

private lemma on_cycle {σ : Perm (Fin k)} {d : Fin k → Fin m} (hd : d ∈ typed m σ)
    {c : Finset (Fin k)} (hc : c ∈ cycles σ) (i : Fin k) (hi : i ∈ c) :
    color d c = (d i).val + 1 ∧ charge d c = c.card * ((d i).val + 1) := by
  have h (j : Fin k) (hj : j ∈ c) : d j = d i := by
    apply const_orb (mem_filter.mp hd).2.2
    rwa [orb_eq_of_mem hc hi]
  have e : charge d c = ∑ _j ∈ c, ((d i).val + 1) := by
    apply sum_congr rfl
    intro j hj
    rw [h j hj]
  rw [sum_const,smul_eq_mul] at e
  refine ⟨?_,e⟩
  rw [color,e,Nat.mul_div_cancel_left _ (cycle_pos hc)]

lemma color_charge (σ : Perm (Fin k)) (d : Fin k → Fin m) (hd : d ∈ typed m σ)
    (c : Finset (Fin k)) (hc : c ∈ cycles σ) :
    color d c * c.card = charge d c := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (cycle_pos hc)
  obtain ⟨e,f⟩ := on_cycle hd hc i hi
  rw [e,f,mul_comm]

lemma color_sum (m : ℕ) (σ : Perm (Fin k)) (W : Finset (Fin k) → ℕ → K) :
    (∑ d ∈ typed m σ, ∏ c ∈ cycles σ, W c (color d c)) =
      ∏ c ∈ cycles σ, ∑ a ∈ palette m, W c a := by
  rw [Finset.prod_sum (κ := fun _ => ℕ) (cycles σ) (fun _ => palette m) W]
  apply Finset.sum_bij (fun d _ c _ => color d c)
  · intro d hd
    apply mem_pi.mpr
    intro c hc
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (cycle_pos hc)
    rw [(on_cycle hd hc i hi).1]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,(d i).isLt⟩,(mem_filter.mp hd).2.1 i⟩
  · intro d hd e he h
    funext i
    have mem := orb_mem_cycles σ i
    have eq := congrFun (congrFun h (orb σ i)) mem
    rw [(on_cycle hd mem i (self_mem_orb σ i)).1,
      (on_cycle he mem i (self_mem_orb σ i)).1] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  · intro f hf
    let a : Fin k → ℕ := fun i => f (orb σ i) (orb_mem_cycles σ i)
    have ha (i : Fin k) : a i ∈ palette m := mem_pi.mp hf _ _
    have hp (i) : 1 ≤ a i ∧ a i ≤ m := mem_Icc.mp (mem_filter.mp (ha i)).1
    let d : Fin k → Fin m := fun i => ⟨a i - 1,by have := hp i;omega⟩
    have hval (i) : (d i).val + 1 = a i := Nat.sub_add_cancel (hp i).1
    have hconst (i) : orb σ (σ i) = orb σ i := by
      apply orb_eq
      exact (cycle_invariant (orb_mem_cycles σ i) i).mpr (self_mem_orb σ i)
    have hd : d ∈ typed m σ := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro i
        rw [hval]
        exact (mem_filter.mp (ha i)).2
      · intro i
        have eq : a (σ i) = a i := by
          unfold a
          congr 1
          exact hconst i
        exact Fin.ext (congrArg (· - 1) eq)
    refine ⟨d,hd,?_⟩
    funext c hc
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (cycle_pos hc)
    rw [(on_cycle hd hc i hi).1,hval]
    unfold a
    congr 1
    exact orb_eq_of_mem hc hi
  · intro d _
    exact (Finset.prod_attach (cycles σ) (fun c => W c (color d c))).symm

lemma color_sign (g : ℕ) (σ : Perm (Fin k)) (d : Fin k → Fin m)
    (hg : g ≤ (cycles σ).card) :
    (-1 : ℝ) ^ (k - g + ((cycles σ).card - g) +
      ∑ c ∈ cycles σ, (color d c - 1) * (c.card - 1)) =
    ∏ c ∈ cycles σ, (-1 : ℝ) ^ (color d c * (c.card - 1)) := by
  have hp (c : Finset (Fin k)) (hc : c ∈ cycles σ) : 1 ≤ color d c := by
    rw [color,Nat.le_div_iff_mul_le (cycle_pos hc),one_mul]
    calc
      _ = ∑ _ ∈ c, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.succ_pos (d i).val
  have hs : (∑ c ∈ cycles σ, (c.card - 1)) + (cycles σ).card = k := by
    calc
      _ = ∑ c ∈ cycles σ, (c.card - 1 + 1) := by rw [Finset.sum_add_distrib];simp
      _ = ∑ c ∈ cycles σ, c.card := sum_congr rfl (fun c hc => Nat.sub_add_cancel (cycle_pos hc))
      _ = k := by rw [cycles_size,Fintype.card_fin]
  have he : (∑ c ∈ cycles σ, color d c * (c.card - 1)) =
      (∑ c ∈ cycles σ, (color d c - 1) * (c.card - 1)) +
      (∑ c ∈ cycles σ, (c.card - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (hp c hc)]
  rw [Finset.prod_pow_eq_pow_sum]
  have exponent : k - g + ((cycles σ).card - g) +
      (∑ c ∈ cycles σ, (color d c - 1) * (c.card - 1)) =
      (∑ c ∈ cycles σ, color d c * (c.card - 1)) + 2 * ((cycles σ).card - g) := by omega
  rw [exponent,pow_add,pow_mul]
  norm_num

end
end WA

namespace WA
noncomputable section
open Finset Equiv Equiv.Perm

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def transitive (α : Type) [Fintype α] [DecidableEq α] : Finset (Perm α) := by
  classical
  exact univ.filter fun σ => ∀ x y, σ.SameCycle x y

lemma transitive_iff (σ : Perm α) : σ ∈ transitive α ↔ ∀ x y, σ.SameCycle x y := by
  classical
  simp [transitive]

lemma transitive_card (ha : 0 < Fintype.card α) :
    (transitive α).card = (Fintype.card α - 1).factorial := by
  by_cases h : 1 < Fintype.card α
  · have eq : transitive α =
        univ.filter (fun σ : Perm α => σ.cycleType = {Fintype.card α}) := by
      ext σ
      rw [transitive_iff, mem_filter, and_iff_right (mem_univ _)]
      constructor
      · intro ht
        have hm (x) : σ x ≠ x := by
          obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card h x
          exact fun e => hy ((ht x y).eq_of_left e).symm
        obtain ⟨x⟩ := Fintype.card_pos_iff.mp ha
        have hs : σ.IsCycle := (isCycle_iff_sameCycle (hm x)).mpr fun {y} =>
          ⟨fun _ => hm y, fun _ => ht x y⟩
        rw [hs.cycleType, eq_univ_of_forall (fun y => mem_support.mpr (hm y)), card_univ]
      · intro ht
        have hs : σ.IsCycle := card_cycleType_eq_one.mp (by simp [ht])
        have hu : σ.support = univ :=
          eq_univ_of_card _ (by rw [← sum_cycleType, ht]; simp)
        exact fun x y => hs.sameCycle (mem_support.mp (by rw [hu]; exact mem_univ x))
          (mem_support.mp (by rw [hu]; exact mem_univ y))
    rw [eq, card_of_cycleType_singleton h le_rfl, Nat.choose_self, mul_one]
  · have h1 : Fintype.card α = 1 := by omega
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have he : transitive α = univ := eq_univ_of_forall fun σ =>
      (transitive_iff σ).mpr fun x y => (Subsingleton.elim x y) ▸ SameCycle.refl σ x
    rw [he, card_univ, Fintype.card_perm, h1]
    rfl

def liftSets (e : α ↪ β) : Finset α ↪ Finset β := ⟨Finset.map e, Finset.map_injective e⟩

lemma cycles_equiv (e : α ≃ β) (σ : Perm α) :
    cycles (e.permCongr σ) = (cycles σ).map (liftSets e.toEmbedding) := by
  have h (x : α) : e.permCongr σ (e x) = e (σ x) := by simp
  ext c
  rw [mem_cycles, mem_map]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_, orb_mem_cycles σ x, (orb_embed e.toEmbedding h x).symm⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨x,rfl⟩ := mem_cycles.mp hd
    exact ⟨e x, orb_embed e.toEmbedding h x⟩

abbrev rest (s : Finset α) := {x : α // x ∉ s}

lemma marked_mem (s : Finset α) (hs : 0 < s.card)
    (σ : Perm s) (hσ : σ ∈ transitive s) (τ : Perm (rest s)) :
    s ∈ cycles (σ.subtypeCongr τ) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
  let e := Function.Embedding.subtype (· ∈ s)
  refine mem_cycles.mpr ⟨x, ?_⟩
  have he := orb_embed e (σ := σ) (τ := σ.subtypeCongr τ)
    (Perm.subtypeCongr.left_apply_subtype σ τ) ⟨x,hx⟩
  change orb _ (e ⟨x,hx⟩) = s
  rw [he]
  ext y
  rw [mem_map]
  exact ⟨fun ⟨z,_,h⟩ => h ▸ z.property,
    fun hy => ⟨⟨y,hy⟩, mem_orb.mpr ((transitive_iff σ).mp hσ _ _), rfl⟩⟩

lemma marked_split (s : Finset α) (σ : Perm α) (hs : s ∈ cycles σ) :
    ∃ u ∈ transitive s, ∃ v : Perm (rest s), u.subtypeCongr v = σ := by
  have h := cycle_invariant hs
  let u : Perm s := σ.subtypePerm h
  let v : Perm (rest s) := σ.subtypePerm fun x => not_congr (h x)
  refine ⟨u, (transitive_iff u).mpr ?_, v, ?_⟩
  · intro x y
    apply sameCycle_subtypePerm.mpr
    rw [← mem_orb, orb_eq_of_mem hs x.property]
    exact y.property
  · apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · rw [Perm.subtypeCongr.left_apply _ _ hx]
      rfl
    · rw [Perm.subtypeCongr.right_apply _ _ hx]
      rfl

lemma marked_erase (s : Finset α) (hs : 0 < s.card)
    (σ : Perm s) (hσ : σ ∈ transitive s) (τ : Perm (rest s)) :
    (cycles (σ.subtypeCongr τ)).erase s =
      (cycles τ).map (liftSets (Function.Embedding.subtype (· ∉ s))) := by
  let e := Function.Embedding.subtype (· ∉ s)
  have he (x : rest s) := orb_embed e (σ := τ) (τ := σ.subtypeCongr τ)
    (Perm.subtypeCongr.right_apply_subtype σ τ) x
  have hm := marked_mem s hs σ hσ τ
  ext c
  rw [mem_erase, mem_map]
  constructor
  · rintro ⟨hn,hc⟩
    obtain ⟨x,rfl⟩ := mem_cycles.mp hc
    have hx : x ∉ s := fun h => hn (orb_eq_of_mem hm h)
    exact ⟨_,orb_mem_cycles τ ⟨x,hx⟩,(he ⟨x,hx⟩).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,rfl⟩ := mem_cycles.mp ha
    change (orb τ x).map e ≠ s ∧ (orb τ x).map e ∈ _
    rw [← he]
    refine ⟨?_, orb_mem_cycles _ _⟩
    intro eq
    have hi := self_mem_orb (σ.subtypeCongr τ) (e x)
    rw [eq] at hi
    exact x.property hi

end
end WA

namespace WA
noncomputable section

open Finset Equiv PowerSeries

/-- A weight of a set of cycles, invariant under relabelling. -/
structure Shape where
  val : ∀ {α : Type} [DecidableEq α], Finset (Finset α) → K
  map_val : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (S : Finset (Finset α)), val (S.map (liftSets e)) = val S

def normFact (k : ℕ) : K := C (1 / (k.factorial : ℝ))

def raw (W : Shape) (k : ℕ) := ∑ σ : Perm (Fin k), W.val (cycles σ)
def avg (W : Shape) (k : ℕ) := normFact k * raw W k

lemma raw_equiv (W : Shape) {α : Type} [Fintype α] [DecidableEq α]
    (k : ℕ) (h : Fintype.card α = k) :
    ∑ σ : Perm α, W.val (cycles σ) = raw W k := by
  let e : α ≃ Fin k := Fintype.equivFinOfCardEq h
  apply Fintype.sum_equiv e.permCongr
  intro σ
  rw [cycles_equiv, W.map_val]

lemma sum_marked (W : Shape) {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : 0 < s.card) :
    (∑ σ : Perm α with s ∈ cycles σ, W.val ((cycles σ).erase s)) =
      ((s.card - 1).factorial : K) * raw W (Fintype.card α - s.card) := by
  let T := transitive s ×ˢ (univ : Finset (Perm (rest s)))
  have e : (∑ z ∈ T, W.val (cycles z.2)) =
      ∑ σ : Perm α with s ∈ cycles σ, W.val ((cycles σ).erase s) := by
    apply Finset.sum_bij (fun z _ => z.1.subtypeCongr z.2)
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _, marked_mem s hs _ (mem_product.mp hz).1 _⟩
    · intro a _ b _ he
      exact Perm.subtypeCongrHom_injective (· ∈ s) he
    · intro σ hσ
      obtain ⟨u,hu,v,he⟩ := marked_split s σ (mem_filter.mp hσ).2
      exact ⟨(u,v), mem_product.mpr ⟨hu, mem_univ _⟩, he⟩
    · intro z hz
      rw [marked_erase s hs _ (mem_product.mp hz).1, W.map_val]
  unfold T at e
  rw [← e, Finset.sum_product]
  simp only
  rw [sum_const, nsmul_eq_mul,
    transitive_card (by simpa using hs), Fintype.card_coe, raw_equiv W (Fintype.card α - s.card)]
  simp [rest, Fintype.card_subtype_compl]

lemma marked_total (W : Shape) (G : ℕ → K) (k : ℕ) :
    (∑ σ : Perm (Fin k), ∑ s ∈ cycles σ, G s.card * W.val ((cycles σ).erase s)) =
      ∑ r ∈ Icc 1 k, (k.choose r : K) *
        (G r * ((r-1).factorial : K) * raw W (k-r)) := by
  let U := (univ : Finset (Fin k))
  let f := fun s : Finset (Fin k) =>
    ∑ σ : Perm (Fin k) with s ∈ cycles σ, G s.card * W.val ((cycles σ).erase s)
  have e : (∑ σ : Perm (Fin k), ∑ s ∈ cycles σ, G s.card * W.val ((cycles σ).erase s)) =
      ∑ s ∈ U.powerset, f s := by
    unfold f
    simp only [sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl ?_
    intro σ _
    rw [← sum_filter]
    have hs : U.powerset.filter (· ∈ cycles σ) = cycles σ := by ext; simp [U]
    rw [hs]
  rw [e, Finset.sum_powerset, show U.card = k by simp [U]]
  have eq : range (k+1) = insert 0 (Icc 1 k) := by
    ext i
    rw [mem_range,mem_insert,mem_Icc]
    omega
  rw [eq, sum_insert (by simp), powersetCard_zero, sum_singleton]
  have h0 : f ∅ = 0 := by
    unfold f
    refine sum_eq_zero (fun σ hσ => ?_)
    have h := cycle_pos (mem_filter.mp hσ).2
    simp at h
  rw [h0, zero_add]
  refine sum_congr rfl ?_
  intro r hr
  have hw (s : Finset (Fin k)) (hs : s ∈ powersetCard r U) :
      f s = G r * ((r-1).factorial : K) * raw W (k-r) := by
    have hcard := (mem_powersetCard.mp hs).2
    have hp : 0 < s.card := hcard.symm ▸ (mem_Icc.mp hr).1
    unfold f
    rw [← Finset.mul_sum, sum_marked W s hp, hcard, Fintype.card_fin, mul_assoc]
  rw [Finset.sum_congr rfl hw, sum_const, nsmul_eq_mul, card_powersetCard, show U.card = k by simp [U]]


lemma norm_choose (k r : ℕ) (h : r ∈ Icc 1 k) :
    normFact k * (k.choose r : K) * ((r-1).factorial : K) =
      C (1 / (r : ℝ)) * normFact (k-r) := by
  have hr := (mem_Icc.mp h).1
  have hk := (mem_Icc.mp h).2
  have e : (k.choose r : ℝ) * ((r : ℝ) * (r-1).factorial) * (k-r).factorial = k.factorial := by
    have hn : r * (r-1).factorial = r.factorial := by
      cases r with
      | zero => omega
      | succ r => exact (Nat.factorial_succ r).symm
    exact_mod_cast (show k.choose r * (r * (r-1).factorial) * (k-r).factorial = _ by
      rw [hn, Nat.choose_mul_factorial_mul_factorial hk])
  unfold normFact
  rw [← map_natCast (C : ℝ →+* K), ← map_natCast (C : ℝ →+* K), ← map_mul, ← map_mul,
    ← map_mul]
  congr 1
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < (k-r).factorial := by exact_mod_cast Nat.factorial_pos (k-r)
  field_simp
  linear_combination e

lemma norm_pointed (W : Shape) (G : ℕ → K) (k : ℕ) :
    normFact k * (∑ σ : Perm (Fin k), ∑ s ∈ cycles σ, G s.card * W.val ((cycles σ).erase s)) =
      ∑ r ∈ Icc 1 k, (C (1/(r : ℝ)) * G r) * avg W (k-r) := by
  rw [marked_total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [avg]
  calc
    _ = normFact k * (k.choose r : K) * ((r-1).factorial : K) * G r * raw W (k-r) := by ring
    _ = _ := by rw [norm_choose k r hr]; ring

end
end WA

namespace WA
noncomputable section
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Pointing a nonempty subset is equivalent to picking one element and a subset
of its complement. The selected element will be first in an ordered list. -/
lemma sum_point_subsets (S : Finset α) (f : Finset α → α → K) :
    (∑ i ∈ S, ∑ J ∈ (S.erase i).powerset, f (insert i J) i) =
      ∑ T ∈ S.powerset, ∑ i ∈ T, f T i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun q _ => ⟨q.2, q.1.erase q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,J⟩ h
    obtain ⟨hi,hJ⟩ := mem_sigma.mp h
    rw [mem_sigma]
    exact ⟨mem_powerset.mpr (insert_subset hi
      ((mem_powerset.mp hJ).trans (erase_subset _ _))), mem_insert_self _ _⟩
  · rintro ⟨T,i⟩ h
    obtain ⟨hT,hi⟩ := mem_sigma.mp h
    rw [mem_sigma]
    exact ⟨mem_powerset.mp hT hi,
      mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp hT))⟩
  · rintro ⟨i,J⟩ h
    have hn : i ∉ J := fun hi => notMem_erase _ _
      (mem_powerset.mp (mem_sigma.mp h).2 hi)
    simp [hn]
  · rintro ⟨T,i⟩ h
    have hi : i ∈ T := (mem_sigma.mp h).2
    simp [hi]
  · intros; rfl

def ordered (P : ℕ → Prop) [DecidablePred P] (b : α → K) (F : Finset α → K)
    (S : Finset α) : K :=
  ∑ J ∈ S.powerset, if P J.card then (J.card.factorial : K) * (∏ i ∈ J, b i) * F (S \ J) else 0

lemma ordered_eq (h : ℕ) (b : α → K) (F : Finset α → K) (S : Finset α) :
    ordered (· = h) b F S =
    (h.factorial : K) * ∑ J ∈ S.powersetCard h, (∏ i ∈ J, b i) * F (S \ J) := by
  unfold ordered
  rw [← sum_filter, Finset.mul_sum]
  apply Finset.sum_congr
  · ext J
    simp
  · intro J hJ
    rw [(mem_powersetCard.mp hJ).2, mul_assoc]

lemma ordered_zero (b : α → K) (F : Finset α → K) (S : Finset α) :
    ordered (· = 0) b F S = F S := by simp [ordered_eq]

lemma ordered_step (P : ℕ → Prop) [DecidablePred P] (b : α → K)
    (F : Finset α → K) (S : Finset α) :
    ordered P b F S = (if P 0 then F S else 0) +
      ∑ i ∈ S, b i * ordered (fun n => P (n+1)) b F (S.erase i) := by
  let term := fun (J : Finset α) => if P J.card then
    (J.card.factorial : K) * (∏ i ∈ J, b i) * F (S \ J) else 0
  let f := fun (T : Finset α) (_i : α) => if P T.card then
    ((T.card-1).factorial : K) * (∏ i ∈ T, b i) * F (S \ T) else 0
  have hs : (∑ i ∈ S, b i * ordered (fun n => P (n+1)) b F (S.erase i)) =
      ∑ T ∈ S.powerset, ∑ i ∈ T, f T i := by
    rw [← sum_point_subsets S f]
    refine sum_congr rfl ?_
    intro i hi
    rw [ordered, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro J hJ
    have hn : i ∉ J := fun hi' => notMem_erase _ _ (mem_powerset.mp hJ hi')
    have he : S \ insert i J = S.erase i \ J := by
      ext a
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    dsimp [f]
    rw [card_insert_of_notMem hn, Nat.add_sub_cancel, prod_insert hn, he]
    split <;> ring
  have e (T : Finset α) (ht : T ≠ ∅) : ∑ i ∈ T, f T i = term T := by
    unfold f term
    rw [sum_const, nsmul_eq_mul]
    have h : T.card * (T.card - 1).factorial = T.card.factorial := by
      have hp : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
      conv_rhs => rw [← Nat.sub_add_cancel hp, Nat.factorial_succ, Nat.sub_add_cancel hp]
    split
    · rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, h]
    · rw [mul_zero]
  rw [hs, ← Finset.add_sum_erase _ _ (mem_powerset.mpr (empty_subset S) : ∅ ∈ S.powerset)]
  change (∑ T ∈ S.powerset, term T) = _
  rw [← Finset.add_sum_erase _ term (mem_powerset.mpr (empty_subset S) : ∅ ∈ S.powerset)]
  simp only [sum_empty,zero_add]
  congr 1
  · simp [term]
  · exact Finset.sum_congr rfl fun T ht => (e T (mem_erase.mp ht).1).symm

end
end WA

namespace WA
noncomputable section
open PowerSeries Finset Equiv

def productShape (b : ℕ → K) : Shape where
  val S := ∏ c ∈ S, b c.card
  map_val e S := by
    rw [prod_map]
    exact prod_congr rfl fun c _ => congrArg b (card_map (f := e) (s := c))

def orderedShape (P : ℕ → Prop) [DecidablePred P] (b : ℕ → K) (F : Shape) : Shape where
  val S := ordered P (fun c => b c.card) F.val S
  map_val e S := by
    rw [ordered, ordered, Finset.sum_powerset, Finset.sum_powerset, card_map]
    apply sum_congr rfl
    intro j _
    rw [powersetCard_map, sum_map]
    apply sum_congr rfl
    intro J _
    have eq : (Finset.mapEmbedding (liftSets e)).toEmbedding J = J.map (liftSets e) := rfl
    have hp : (∏ c ∈ J.map (liftSets e), b c.card) = ∏ c ∈ J, b c.card := by
      rw [prod_map]
      exact prod_congr rfl fun c _ => congrArg b (card_map (f := e) (s := c))
    rw [eq, card_map, hp, ← Finset.map_sdiff, F.map_val]

def plain (m w : ℕ) (L : ℕ → ℕ) := productShape fun r => marks m L 0 r * C (w : ℝ)
def hyper (m w : ℕ) (L : ℕ → ℕ) (op : Bool) :=
  orderedShape (fun j => op = true ∨ j = 0) (marks m L 1) (plain m w L)
def traceShape (m w : ℕ) (L : ℕ → ℕ) (g : ℕ) (op : Bool) :=
  orderedShape (· = g) (marks m L 2) (hyper m w L op)
def totalShape (m : ℕ) (W : Shape) := ∑ k ∈ range (m+1), avg W k

variable {α : Type} [DecidableEq α]

lemma hyper_false (m w : ℕ) (L : ℕ → ℕ) (S : Finset (Finset α)) :
    (hyper m w L false).val S = (plain m w L).val S := by
  change ordered (fun j => false = true ∨ j = 0) _ _ _ = _
  simp only [ordered, Bool.false_eq_true, false_or]
  exact ordered_zero _ _ _

lemma trace_zero (m w : ℕ) (L : ℕ → ℕ) (op : Bool) (S : Finset (Finset α)) :
    (traceShape m w L 0 op).val S = (hyper m w L op).val S := ordered_zero _ _ _

lemma hyper_true (m w : ℕ) (L : ℕ → ℕ) (S : Finset (Finset α)) :
    (traceShape m w L 0 true).val S = (traceShape m w L 0 false).val S +
    ∑ c ∈ S, marks m L 1 c.card * (traceShape m w L 0 true).val (S.erase c) := by
  simp only [trace_zero, hyper_false]
  have h := ordered_step (fun j => true = true ∨ j = 0)
    (fun c : Finset α => marks m L 1 c.card) (plain m w L).val S
  simpa [hyper, orderedShape, ordered] using h

lemma trace_succ (m w : ℕ) (L : ℕ → ℕ) (g : ℕ) (op : Bool) (S : Finset (Finset α)) :
    (traceShape m w L (g+1) op).val S =
      ∑ c ∈ S, marks m L 2 c.card * (traceShape m w L g op).val (S.erase c) := by
  have h := ordered_step (· = g+1)
    (fun c : Finset α => marks m L 2 c.card) (hyper m w L op).val S
  simpa [traceShape, orderedShape, ordered] using h

end
end WA

namespace WA
noncomputable section
open PowerSeries Finset Equiv

def vanishes (W : Shape) := ∀ {α : Type} [DecidableEq α] (S : Finset (Finset α)),
  (X : K)^(∑ c ∈ S, c.card) ∣ W.val S

lemma marks_dvd (m : ℕ) (L : ℕ → ℕ) (s r : ℕ) : (X : K)^r ∣ marks m L s r := by
  apply Finset.dvd_sum
  intro d hd
  have h := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hr : r ≤ d * r := Nat.le_mul_of_pos_left r h
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X hr) _) _

lemma ordered_dvd (P : ℕ → Prop) [DecidablePred P] (b : ℕ → K) (F : Shape)
    (hb : ∀ r, (X : K)^r ∣ b r) (hF : vanishes F) : vanishes (orderedShape P b F) := by
  intro α _ S
  change _ ∣ ordered P _ _ _
  apply Finset.dvd_sum
  intro J hJ
  split
  · have hd : (X : K)^(∑ c ∈ J, c.card) ∣ ∏ c ∈ J, b c.card := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun _ _ => hb _)
    rw [← Finset.sum_sdiff (mem_powerset.mp hJ), add_comm, pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hd _) (hF _)
  · exact dvd_zero _

lemma trace_dvd (m w : ℕ) (L : ℕ → ℕ) (g : ℕ) (op : Bool) :
    vanishes (traceShape m w L g op) := by
  apply ordered_dvd _ _ _ (marks_dvd _ _ _)
  apply ordered_dvd _ _ _ (marks_dvd _ _ _)
  intro α _ S
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun c _ =>
    dvd_mul_of_dvd_left (marks_dvd m L 0 c.card) _

lemma avg_dvd (F : Shape) (hf : vanishes F) (k : ℕ) : (X : K)^k ∣ avg F k := by
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro σ _
  simpa only [cycles_size, Fintype.card_fin] using hf (cycles σ)

lemma total_constant (m w : ℕ) (L : ℕ → ℕ) :
    constantCoeff (totalShape m (traceShape m w L 0 false)) = 1 := by
  rw [totalShape, map_sum, sum_eq_single 0]
  · have e (σ : Perm (Fin 0)) : cycles σ = ∅ := by simp [cycles]
    simp [avg, raw, trace_zero, hyper_false, plain, productShape, e, normFact]
  · intro k _ hk
    have h := X_pow_dvd_iff.mp (avg_dvd _ (trace_dvd m w L 0 false) k) 0 (Nat.pos_of_ne_zero hk)
    rwa [coeff_zero_eq_constantCoeff] at h
  · simp

end
end WA

namespace WA
noncomputable section
open PowerSeries Finset Equiv

def markedSum (W : Shape) (G : ℕ → K) (k : ℕ) :=
  normFact k * (∑ σ : Perm (Fin k), ∑ s ∈ cycles σ, G s.card * W.val ((cycles σ).erase s))

lemma marked_cut (m : ℕ) (L : ℕ → ℕ) (s : ℕ) (W : Shape) (hw : vanishes W) :
    cut m (∑ k ∈ range (m+1), markedSum W (marks m L s) k) =
      cut m (pointed m L s * totalShape m W) := by
  simp only [markedSum, norm_pointed]
  exact cutoff_mul m (fun r => C (1 / (r : ℝ)) * marks m L s r) (avg W)
    (fun r => dvd_mul_of_dvd_right (marks_dvd _ _ _ _) _) (avg_dvd _ hw)

lemma succ_cut (m w : ℕ) (L : ℕ → ℕ) (g : ℕ) (op : Bool) :
    cut m (totalShape m (traceShape m w L (g+1) op)) =
      cut m (pointed m L 2 * totalShape m (traceShape m w L g op)) := by
  rw [← marked_cut _ _ _ _ (trace_dvd _ _ _ _ _)]
  simp only [totalShape, avg, raw, trace_succ, markedSum]

lemma hyper_cut (m w : ℕ) (L : ℕ → ℕ) :
    cut m (totalShape m (traceShape m w L 0 true)) =
      cut m (totalShape m (traceShape m w L 0 false) +
        pointed m L 1 * totalShape m (traceShape m w L 0 true)) := by
  rw [map_add, ← marked_cut _ _ _ _ (trace_dvd _ _ _ _ _), ← map_add]
  have eq (k : ℕ) : avg (traceShape m w L 0 true) k =
      avg (traceShape m w L 0 false) k + markedSum (traceShape m w L 0 true) (marks m L 1) k := by
    rw [avg, raw, avg, raw, markedSum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun σ _ => hyper_true m w L (cycles σ))
  rw [totalShape, totalShape, ← Finset.sum_add_distrib]
  exact congrArg (cut m) (sum_congr rfl (fun k _ => eq k))

lemma euler_mark (m w : ℕ) (L : ℕ → ℕ) (r : ℕ) :
    euler (marks m L 0 r * C (w : ℝ)) = C (w : ℝ) * marks m L 1 r := by
  have hC (c : ℝ) : euler (C c) = 0 := by simp [euler_as_derivative]
  rw [euler_mul, hC, mul_zero, add_zero]
  simp only [marks, pow_zero, map_one, mul_one,
    euler_sum, base, euler_C_mul_X_pow, pow_one]
  rw [mul_comm]

lemma euler_plain (m w : ℕ) (L : ℕ → ℕ) (k : ℕ) :
    euler (avg (traceShape m w L 0 false) k) =
      C (w : ℝ) * markedSum (traceShape m w L 0 false) (marks m L 1) k := by
  have hn : euler (normFact k) = 0 := by simp [normFact, euler_as_derivative]
  rw [avg, euler_mul, hn, zero_mul, zero_add, markedSum, mul_left_comm, raw, euler_sum,
    Finset.mul_sum (a := C (w : ℝ))]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [trace_zero,hyper_false,plain,productShape,euler_prod,euler_mark,
    Finset.mul_sum,mul_assoc]

lemma euler_cut (m w : ℕ) (L : ℕ → ℕ) :
    cut m (euler (totalShape m (traceShape m w L 0 false))) =
    cut m (C (w : ℝ) * pointed m L 1 * totalShape m (traceShape m w L 0 false)) := by
  rw [mul_assoc, map_mul, ← marked_cut _ _ _ _ (trace_dvd _ _ _ _ _), ← map_mul, totalShape,
    euler_sum, Finset.mul_sum]
  exact congrArg (cut m) (sum_congr rfl fun k _ => euler_plain m w L k)

end
end WA

namespace WA
noncomputable section
open PowerSeries Equiv Finset

variable {α : Type} [DecidableEq α] {k m : ℕ}

lemma split_prod {R : Type} [CommMonoid R] (S J U : Finset α) (hJ : J ⊆ S) (hU : U ⊆ S \ J)
    (f g h : α → R) :
    (∏ i ∈ S, if i ∈ J then f i else if i ∈ U then g i else h i) =
      (∏ i ∈ J, f i) * ((∏ i ∈ U, g i) * (∏ i ∈ (S \ J) \ U, h i)) := by
  rw [Finset.prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hJ,
    filter_notMem_eq_sdiff, Finset.prod_ite, filter_mem_eq_inter,
    inter_eq_right.mpr hU, filter_notMem_eq_sdiff]

def unitWeight (w : ℕ) (L : ℕ → ℕ) (J U : Finset (Finset α))
    (c : Finset α) (a : ℕ) : K :=
  base L a c.card * C (if c ∈ J then ((a*c.card : ℕ) : ℝ)^2
    else if c ∈ U then ((a*c.card : ℕ) : ℝ) else (w : ℝ))

lemma unit_sum (m w : ℕ) (L : ℕ → ℕ) (J U : Finset (Finset α)) (c : Finset α) :
    (∑ a ∈ palette m, unitWeight w L J U c a) =
      if c ∈ J then marks m L 2 c.card else
      if c ∈ U then marks m L 1 c.card else marks m L 0 c.card * C (w : ℝ) := by
  by_cases hJ : c ∈ J
  · simp [unitWeight, hJ, marks]
  by_cases hU : c ∈ U <;> simp [unitWeight, hJ, hU, marks, Finset.sum_mul]

lemma shape_expand (m w g : ℕ) (L : ℕ → ℕ) (op : Bool) (S : Finset (Finset α)) :
    (traceShape m w L g op).val S =
    (g.factorial : K) * ∑ J ∈ S.powersetCard g, ∑ U ∈ (S \ J).powerset,
      if op = true ∨ U = ∅ then
        (U.card.factorial : K) * ∏ c ∈ S, ∑ a ∈ palette m, unitWeight w L J U c a
      else 0 := by
  change ordered (· = g) (fun c : Finset α => marks m L 2 c.card) (hyper m w L op).val S = _
  rw [ordered_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  simp only [hyper,orderedShape,ordered,plain,productShape,Finset.mul_sum,
    card_eq_zero,unit_sum]
  apply Finset.sum_congr rfl
  intro U hU
  rw [split_prod S J U (mem_powersetCard.mp hJ).1 (mem_powerset.mp hU)]
  split <;> ring

def size (d : Fin k → Fin m) := ∑ i, ((d i).val + 1)
def signProduct (g : ℕ) (L : ℕ → ℕ) (d : Fin k → Fin m) (σ : Perm (Fin k)) : ℝ :=
  (-1 : ℝ) ^ (k - g + ((cycles σ).card - g) +
    ∑ c ∈ cycles σ, (color d c - 1) * (c.card - 1)) *
  (∏ c ∈ cycles σ, (L (color d c) : ℝ))

lemma base_prod (g : ℕ) (L : ℕ → ℕ) (σ : Perm (Fin k)) (d : Fin k → Fin m)
    (hd : d ∈ typed m σ) (hg : g ≤ (cycles σ).card) :
    (∏ c ∈ cycles σ, base L (color d c) c.card) =
      C (signProduct g L d σ) * X ^ (size d) := by
  unfold base signProduct
  rw [color_sign g σ d hg, Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum _ _ (X : K)]
  have e : (∑ c ∈ cycles σ, color d c * c.card) = size d :=
    (Finset.sum_congr rfl fun c hc => color_charge σ d hd c hc).trans (cycles_sum σ _)
  rw [e]

lemma unit_prod (w g : ℕ) (L : ℕ → ℕ) (σ : Perm (Fin k)) (d : Fin k → Fin m)
    (hd : d ∈ typed m σ) (J U : Finset (Finset (Fin k)))
    (hJ : J ∈ (cycles σ).powersetCard g) (hU : U ∈ (cycles σ \ J).powerset) :
    (∏ c ∈ cycles σ, unitWeight w L J U c (color d c)) =
    C (signProduct g L d σ) * X^(size d) *
    C ((∏ c ∈ J, (charge d c : ℝ)^2) *
      ((∏ c ∈ U, (charge d c : ℝ)) * (w : ℝ)^((cycles σ).card - g - U.card))) := by
  obtain ⟨hj,he⟩ := mem_powersetCard.mp hJ
  have hu := mem_powerset.mp hU
  have hg : g ≤ (cycles σ).card := he ▸ Finset.card_le_card hj
  unfold unitWeight
  rw [Finset.prod_mul_distrib, base_prod g L σ d hd hg, ← map_prod]
  have eq : (∏ c ∈ cycles σ,
      if c ∈ J then ((color d c * c.card : ℕ) : ℝ)^2
      else if c ∈ U then ((color d c * c.card : ℕ) : ℝ) else (w : ℝ)) =
      ∏ c ∈ cycles σ,
        if c ∈ J then (charge d c : ℝ)^2 else if c ∈ U then (charge d c : ℝ) else (w : ℝ) :=
    Finset.prod_congr rfl (fun c hc => by rw [color_charge σ d hd c hc])
  rw [eq, split_prod (cycles σ) J U hj hu, Finset.prod_const, card_sdiff_of_subset hu,
    card_sdiff_of_subset hj, he]

end
end WA

namespace WA
noncomputable section
open Equiv Finset PowerSeries
variable {k m : ℕ}

def traceReal (w g : ℕ) (L : ℕ → ℕ) (op : Bool) (d : Fin k → Fin m) (σ : Perm (Fin k)) : ℝ :=
  signProduct g L d σ * (g.factorial : ℝ) * ∑ J ∈ (cycles σ).powersetCard g,
    (∏ c ∈ J, (charge d c : ℝ)^2) * ∑ U ∈ (cycles σ \ J).powerset,
       if op = true ∨ U = ∅ then
         (U.card.factorial : ℝ) * (∏ c ∈ U, (charge d c : ℝ)) *
           (w : ℝ)^((cycles σ).card - g - U.card)
       else 0

lemma trace_expand (w g : ℕ) (L : ℕ → ℕ) (op : Bool)
    (σ : Perm (Fin k)) (d : Fin k → Fin m) (hd : d ∈ typed m σ) :
    C (traceReal w g L op d σ) * X^(size d) =
    (g.factorial : K) * ∑ J ∈ (cycles σ).powersetCard g, ∑ U ∈ (cycles σ \ J).powerset,
      if op = true ∨ U = ∅ then
        (U.card.factorial : K) * ∏ c ∈ cycles σ, unitWeight w L J U c (color d c)
      else 0 := by
  unfold traceReal
  rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [map_mul, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  rw [unit_prod w g L σ d hd J U hJ hU]
  split <;> simp only [map_mul,map_zero,map_natCast] <;> ring

lemma shape_trace (m w g : ℕ) (L : ℕ → ℕ) (op : Bool) (σ : Perm (Fin k)) :
    (traceShape m w L g op).val (cycles σ) =
      ∑ d ∈ typed m σ, C (traceReal w g L op d σ) * X^(size d) := by
  rw [shape_expand, Finset.sum_congr rfl (fun d hd => trace_expand w g L op σ d hd),
    ← Finset.mul_sum]
  congr 1
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  by_cases e : op = true ∨ U = ∅
  · simp only [ite_eq_left e, ← Finset.mul_sum, color_sum m σ (unitWeight w L J U)]
  · simp only [ite_eq_right e, sum_const_zero]

end
end WA

namespace WA
noncomputable section
open PowerSeries Equiv Finset

def lists (m k : ℕ) := univ.filter fun d : Fin k → Fin m =>
  size d = m ∧ ∀ i, ¬ 3 ∣ ((d i).val + 1)
def stabil {m k : ℕ} (d : Fin k → Fin m) := univ.filter fun σ : Perm (Fin k) =>
  ∀ i, d (σ i) = d i

lemma raw_coeff (m w g k : ℕ) (L : ℕ → ℕ) (op : Bool) :
    coeff m (raw (traceShape m w L g op) k) =
      ∑ d ∈ lists m k, ∑ σ ∈ stabil d, traceReal w g L op d σ := by
  simp only [raw, shape_trace, map_sum, coeff_C_mul_X_pow]
  simp only [typed, lists, stabil,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : size d = m
  · by_cases e : ∀ i, ¬ 3 ∣ ((d i).val + 1) <;> simp [e,h]
  · simp [h, Ne.symm h]

lemma count_total (m w g : ℕ) (L : ℕ → ℕ) (op : Bool)
    (χ : (k : ℕ) → (Fin k → Fin m) → ℤ)
    (hh : ∀ k, k ≤ m → ∀ d ∈ lists m k, ((stabil d).card : ℝ) * (χ k d : ℝ) =
      ∑ σ ∈ stabil d, traceReal w g L op d σ) :
    (∑ k ∈ range (m+1), ∑ d ∈ lists m k,
      (χ k d : ℝ) * ((stabil d).card : ℝ) / (k.factorial : ℝ)) =
        coeff m (totalShape m (traceShape m w L g op)) := by
  rw [totalShape, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [avg,normFact,coeff_C_mul,raw_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← hh k (Nat.le_of_lt_succ (mem_range.mp hk)) d hd]
  ring

end
end WA

open WA


theorem Conjectures.LanglandsBridges.WeightedAbelEulerPair : (by
  classical
  exact
    ∀ (g m : ℕ) (L : ℕ → ℕ), 1 < g → 2 * g - 2 < m →
      let w := 2 * g - 2
      let X := (PowerSeries.X : PowerSeries ℝ)
      let F := ∏ d ∈ Finset.Icc 1 m, if 3 ∣ d then 1 else
        if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d)
      let E := fun P : PowerSeries ℝ =>
        PowerSeries.mk (fun n : ℕ => (n : ℝ) * PowerSeries.coeff n P)
      let D := E F * F⁻¹
      let B := E D
      let Lists := fun k : ℕ =>
        (Finset.univ : Finset (Fin k → Fin m)).filter (fun d =>
          (∑ i, ((d i).val + 1)) = m ∧ ∀ i, ¬ 3 ∣ ((d i).val + 1))
      let group := fun (k : ℕ) (d : Fin k → Fin m) =>
        (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => ∀ i, d (σ i) = d i)
      let cycles := fun (k : ℕ) (σ : Equiv.Perm (Fin k)) =>
        (Finset.univ : Finset (Fin k)).image (fun i =>
          (Finset.univ : Finset (Fin k)).filter (fun j => ∃ z : ℤ, (σ ^ z) i = j))
      let tr := fun (op : Bool) (k : ℕ) (d : Fin k → Fin m) (σ : Equiv.Perm (Fin k)) =>
        let S := cycles k σ
        let b := fun C : Finset (Fin k) => ∑ i ∈ C, ((d i).val + 1)
        let a := fun C : Finset (Fin k) => b C / C.card
        let sign := k - g + (S.card - g) + ∑ C ∈ S, (a C - 1) * (C.card - 1)
        (-1 : ℝ) ^ sign * (∏ C ∈ S, (L (a C) : ℝ)) * (Nat.factorial g : ℝ) *
          ∑ J ∈ S.powersetCard g,
            (∏ C ∈ J, (b C : ℝ) ^ 2) *
              ∑ U ∈ (S \ J).powerset,
                if op = true ∨ U = ∅ then
                  (Nat.factorial U.card : ℝ) * (∏ C ∈ U, (b C : ℝ)) *
                    (w : ℝ) ^ (S.card - g - U.card)
                else 0
      ∀ χ : Bool → (k : ℕ) → (Fin k → Fin m) → ℤ,
        (∀ op k, k ≤ m → ∀ d ∈ Lists k,
          ((group k d).card : ℝ) * (χ op k d : ℝ) =
            ∑ σ ∈ group k d, tr op k d σ) →
        let total := fun op : Bool =>
          ∑ k ∈ Finset.range (m + 1), ∑ d ∈ Lists k,
            (χ op k d : ℝ) * ((group k d).card : ℝ) / (Nat.factorial k : ℝ)
        total false = PowerSeries.coeff m (B ^ g * F ^ w) ∧
        total true = PowerSeries.coeff m (B ^ g * F ^ w * (1 - D)⁻¹)) := by
  classical
  intro g m L hg hm w X F E D B Lists group cycles tr χ hh total
  let T := fun j op => totalShape m (traceShape m w L j op)
  have e (op : Bool) : total op = PowerSeries.coeff m (T g op) :=
    count_total m w g L op (χ op) (hh op)
  rw [e, e]
  exact recurrence m w g L (by omega) T (total_constant m w L)
    (euler_cut m w L) (hyper_cut m w L) (succ_cut m w L)
