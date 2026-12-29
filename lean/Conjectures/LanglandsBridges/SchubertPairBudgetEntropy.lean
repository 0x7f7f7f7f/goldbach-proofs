import Mathlib

noncomputable section
open Classical Finset
namespace SchubertBudget

section
variable {I : Type} [Fintype I]

abbrev Shape (I : Type) (r : ℕ) := I → Fin (r+1)
def count {r : ℕ} (x : Shape I r) (i : I) : ℕ := (x i).val

def good (c : I → ℕ) (r b : ℕ) : Finset (Shape I r) :=
  univ.filter fun x => (∑ i, count x i) = r ∧ (∑ i, c i * count x i) ≤ b

def mass {r : ℕ} (q : I → ℕ) (x : Shape I r) :=
  (r.factorial / ∏ i, (count x i).factorial) * ∏ i, q i ^ (count x i)

def total (c q : I → ℕ) (r b : ℕ) := ∑ x ∈ good c r b, mass q x

def types (I : Type) [Fintype I] (r : ℕ) : Finset (Shape I r) :=
  univ.filter fun x => (∑ i, count x i) = r

theorem count_sum {r : ℕ} {x : Shape I r} :
    x ∈ types I r ↔ ∑ i, count x i = r := by simp [types]

theorem sum_pow (q : I → ℕ) (r : ℕ) :
    (∑ i, q i) ^ r = ∑ x ∈ types I r, mass q x := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag,eq_comm]
  refine sum_bij (fun x _ => count x) ?_ ?_ ?_ ?_
  · exact fun x h => mem_piAntidiag.mpr ⟨count_sum.mp h,fun i _ => mem_univ i⟩
  · intro x _ y _ e
    exact funext fun i => Fin.ext (congrFun e i)
  · intro y hy
    have e := (mem_piAntidiag.mp hy).1
    have hle (i) : y i ≤ r := e ▸ single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact ⟨fun i => ⟨y i,Nat.lt_succ_of_le (hle i)⟩,count_sum.mpr e,rfl⟩
  · intro x h
    simp only [mass, Nat.multinomial,count_sum.mp h,Nat.cast_id]

theorem profile_card {r : ℕ} (S : Finset (Shape I r)) :
    S.card ≤ (r+1) ^ Fintype.card I := by
  simpa [Shape,Fintype.card_fun] using card_le_univ S

theorem full_budget (c q : I → ℕ) (d : ℕ) (hd : ∑ i, q i = d ^ 2)
    (r b : ℕ) (h : ∀ i, r * c i ≤ b) : total c q r b = d ^ (2*r) := by
  have hg : good c r b = types I r := by
    ext x
    rw [good,mem_filter,count_sum]
    refine ⟨fun h => h.2.1,fun e => ⟨mem_univ _,e,?_⟩⟩
    by_cases hr : r = 0
    · subst r
      simp [count]
    apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
    rw [mul_sum]
    calc
      _ ≤ ∑ i, b * count x i := sum_le_sum (fun i _ => by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (h i))
      _ = _ := by rw [← mul_sum,e,mul_comm]
  rw [total,hg,← SchubertBudget.sum_pow,hd,pow_mul]
end

section
variable {I : Type} [Fintype I]

theorem coord_mode (x y : ℕ) :
    x.factorial * x^y ≤ y.factorial * x^x := by
  rcases le_total x y with h|h
  · have e : x.factorial * x^(y-x) ≤ y.factorial := calc
      _ ≤ x.factorial * (x+1)^(y-x) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (x+(y-x)).factorial := Nat.factorial_mul_pow_le_factorial
      _ = _ := by rw [Nat.add_sub_of_le h]
    simpa only [mul_assoc,← pow_add,Nat.sub_add_cancel h] using Nat.mul_le_mul_right (x^x) e
  · have e : x.factorial ≤ y.factorial * x^(x-y) := calc
      _ = y.factorial * x.descFactorial (x-y) := by
        simpa only [Nat.sub_sub_self h] using
          (Nat.factorial_mul_descFactorial (show x-y ≤ x by omega)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    simpa only [mul_assoc,← pow_add,Nat.sub_add_cancel h] using Nat.mul_le_mul_right (x^y) e

theorem mass_spec {r : ℕ} {x : Shape I r} (hx : x ∈ types I r) (q : I → ℕ) :
    (∏ i, (count x i).factorial) * mass q x = r.factorial * (∏ i, q i ^ count x i) := by
  have h := Nat.multinomial_spec univ (count x)
  rw [Nat.multinomial,count_sum.mp hx] at h
  rw [mass,← mul_assoc,h]

/-- The frequency vector is a mode of its own multinomial law, without division
or any assumptions that all its coordinates are strictly positive. -/
theorem mode {r : ℕ} {x y : Shape I r} (hx : x ∈ types I r) (hy : y ∈ types I r) :
    mass (count x) y ≤ mass (count x) x := by
  let fx := ∏ i, (count x i).factorial
  let fy := ∏ i, (count y i).factorial
  have fxp : 0 < fx := prod_pos fun i _ => Nat.factorial_pos _
  have fyp : 0 < fy := prod_pos fun i _ => Nat.factorial_pos _
  have h : fx * (∏ i, count x i ^ count y i) ≤ fy * (∏ i, count x i ^ count x i) := by
    unfold fx fy
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod fun i _ => coord_mode _ _
  apply Nat.le_of_mul_le_mul_left _ (mul_pos fxp fyp)
  rw [mul_assoc, mul_comm fx fy, mul_assoc]
  rw [show fy * _ = _ from mass_spec hy (count x),
      show fx * mass (count x) x = _ from mass_spec hx (count x),
      mul_left_comm fx, mul_left_comm fy]
  exact Nat.mul_le_mul_left _ h

def coeffWeight {r : ℕ} (q : I → ℕ) (x : Shape I r) := ∏ i, q i ^ count x i
def poly (I : Type) [Fintype I] (r : ℕ) := (r + 1) ^ Fintype.card I

theorem sandwich (q : I → ℕ) {r : ℕ} {x : Shape I r} (h : x ∈ types I r) :
    mass q x * coeffWeight (count x) x ≤ r^r * coeffWeight q x ∧
    r^r * coeffWeight q x ≤ poly I r * (mass q x * coeffWeight (count x) x) := by
  have S : ∑ y ∈ types I r, mass (count x) y = r ^ r := by
    rw [← SchubertBudget.sum_pow, count_sum.mp h]
  have swap : mass q x * coeffWeight (count x) x = mass (count x) x * coeffWeight q x := by
    unfold mass coeffWeight
    ac_rfl
  rw [swap, ← S,← mul_assoc]
  constructor
  · exact Nat.mul_le_mul_right _ (single_le_sum (fun _ _ => Nat.zero_le _) h)
  · apply Nat.mul_le_mul_right
    calc
      _ ≤ ∑ _y ∈ types I r, mass (count x) x := sum_le_sum (fun _ hy => mode h hy)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (profile_card _)
end

section
variable {I : Type} [Fintype I]

def simplex (c : I → ℕ) (α : ℝ) := {p : I → ℝ |
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, (c i : ℝ) * p i) ≤ α}

def ent (q : I → ℕ) (p : I → ℝ) :=
  ∑ i, (p i * Real.log (q i) - p i * Real.log (p i))

lemma ent_eq {q : I → ℕ} (hq : ∀ i, 0 < q i) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ent q p = ∑ i, if 0 < p i then p i * Real.log ((q i : ℝ) / p i) else 0 := by
  unfold ent
  apply sum_congr rfl
  intro i _
  split
  next hi =>
    rw [Real.log_div (by exact_mod_cast (hq i).ne') hi.ne',mul_sub]
  next hi => simp [le_antisymm (not_lt.mp hi) (hp i)]

theorem ent_cont (q : I → ℕ) : Continuous (ent q) := by
  unfold ent
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).mul continuous_const).sub
    (Real.continuous_mul_log.comp (continuous_apply i))

lemma prob_le {c : I → ℕ} {α : ℝ} {p : I → ℝ} (h : p ∈ simplex c α) (i : I) :
    p i ≤ 1 := by
  simpa only [h.2.1] using single_le_sum (f := p) (fun j _ => h.1 j) (mem_univ i)

theorem compact (c : I → ℕ) (α : ℝ) : IsCompact (simplex c α) := by
  let W : Set (I → ℝ) := Set.Icc 0 1
  have eq : simplex c α = W ∩ {p | (∑ i, p i) = 1} ∩ {p | (∑ i, (c i : ℝ) * p i) ≤ α} := by
    ext p
    exact ⟨fun h => ⟨⟨⟨h.1, prob_le h⟩,h.2.1⟩,h.2.2⟩,
      fun h => ⟨h.1.1.1,h.1.2,h.2⟩⟩
  rw [eq]
  have sc : Continuous (fun p : I → ℝ => ∑ i, p i) := by fun_prop
  have wc : Continuous (fun p : I → ℝ => ∑ i, (c i : ℝ) * p i) := by fun_prop
  exact (isCompact_Icc.inter_right (isClosed_eq sc continuous_const)).inter_right
    (isClosed_le wc continuous_const)

theorem feasible {c : I → ℕ} (i : I) (hi : c i = 0) {α : ℝ} (ha : 0 ≤ α) :
    (simplex c α).Nonempty := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,?_,?_,?_⟩
  · intro j; dsimp; split <;> norm_num
  · simp
  · simp [mul_ite,hi,ha]
end

section
variable {I : Type} [Fintype I]

lemma ent_pos {c q : I → ℕ} {d : ℕ} (hq : ∀ i, 0 < q i) (i₀ : I) (hc : c i₀ = 0)
    (hd : 1 < d) (hs : ∑ i, q i = d ^ 2) {α : ℝ} (ha : 0 < α) :
    ∃ p ∈ simplex c α, 0 < ent q p := by
  classical
  let N : ℝ := ∑ i, (q i : ℝ)
  have hN : 1 < N := by
    have h : 1 < ∑ i, q i := by rw [hs]; nlinarith
    unfold N
    exact_mod_cast h
  let B := ∑ i, (c i : ℝ) * q i
  have hB : 0 ≤ B := sum_nonneg (fun i _ => by positivity)
  let t := min (1 / N) (α / (B + 1))
  have hN0 : 0 < N := by linarith
  have ht : 0 < t := by unfold t; positivity
  have tN : t * N ≤ 1 := (le_div_iff₀ hN0).mp (min_le_left _ _)
  have tB : t * (B+1) ≤ α := (le_div_iff₀ (by positivity : 0 < B+1)).mp (min_le_right _ _)
  let p := fun i => t * (q i : ℝ) + if i = i₀ then 1 - t*N else 0
  have pos (i) : 0 < p i := by
    have hu : 0 < (q i : ℝ) := by exact_mod_cast hq i
    exact add_pos_of_pos_of_nonneg (mul_pos ht hu)
      (ite_nonneg (by linarith) le_rfl)
  have hf : p ∈ simplex c α := by
    refine ⟨fun i => (pos i).le,?_,?_⟩
    · unfold p
      rw [sum_add_distrib,← mul_sum]
      change t * N + _ = _
      simp
    · have expand (i) : (c i : ℝ) * p i = t * ((c i : ℝ) * q i) := by
        unfold p
        by_cases e : i = i₀
        · simp [e,hc]
        · rw [ite_eq_right e,add_zero,mul_left_comm]
      simp_rw [expand]
      rw [← mul_sum]
      exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le) tB
  have strict : ∃ i, p i < q i := by
    by_contra! h
    exact (not_le_of_gt hN) ((sum_le_sum (fun i _ => h i)).trans_eq hf.2.1)
  obtain ⟨j,hj⟩ := strict
  refine ⟨p,hf,?_⟩
  rw [ent_eq hq p hf.1]
  simp only [ite_eq_left (pos _)]
  apply sum_pos'
  · intro i _
    have hqi : (1:ℝ) ≤ q i := by exact_mod_cast hq i
    exact mul_nonneg (pos i).le (Real.log_nonneg ((one_le_div (pos i)).mpr
      ((prob_le hf i).trans hqi)))
  · exact ⟨j,mem_univ _,mul_pos (pos j) (Real.log_pos ((one_lt_div (pos j)).mpr hj))⟩
end

section
variable {I : Type} [Fintype I]

def freq {r : ℕ} (x : Shape I r) := fun i => (count x i : ℝ) / (r : ℝ)

theorem of_good {r : ℕ} {x : Shape I r} {c : I → ℕ} {b : ℕ} (h : x ∈ good c r b) :
    x ∈ types I r ∧ (∑ i, c i * count x i) ≤ b :=
  ⟨count_sum.mpr (mem_filter.mp h).2.1, (mem_filter.mp h).2.2⟩

theorem freq_mem {r : ℕ} (hr : 0 < r) {x : Shape I r} {c : I → ℕ} {α : ℝ} (ha : 0 ≤ α)
    (h : x ∈ good c r ⌊α * (r : ℝ)⌋₊) : freq x ∈ simplex c α := by
  obtain ⟨hy,hc⟩ := of_good h
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold freq
  refine ⟨fun _ => by positivity,?_,?_⟩
  · rw [← sum_div,← Nat.cast_sum, count_sum.mp hy,div_self hrr.ne']
  · simp_rw [← mul_div_assoc]
    rw [← sum_div,div_le_iff₀ hrr]
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (mul_nonneg ha hrr.le))

open Filter in
theorem approximate {c : I → ℕ} (j : I) (hj : c j = 0)
    {p : I → ℝ} {α : ℝ} (hp : p ∈ simplex c α) :
    ∃ x : ∀ r, Shape I r,
      (∀ r : ℕ, x r ∈ good c r ⌊α * (r : ℝ)⌋₊) ∧
      Tendsto (fun r => freq (x r)) atTop (nhds p) := by
  classical
  let n (r : ℕ) := fun i => ⌊p i * (r : ℝ)⌋₊
  have bound (r i) : (n r i : ℝ) ≤ p i * (r : ℝ) :=
    Nat.floor_le (mul_nonneg (hp.1 i) (Nat.cast_nonneg _))
  have enough (r) : ∑ i, n r i ≤ r := by
    have e := sum_le_sum (s := univ) fun i _ => bound r i
    rw [← sum_mul, hp.2.1,one_mul,← Nat.cast_sum] at e
    exact_mod_cast e
  let fill (r) := r - ∑ i, n r i
  let cnt (r) (i) := n r i + if i = j then fill r else 0
  have sum (r) : ∑ i, cnt r i = r := by
    simp [cnt,sum_add_distrib,fill, Nat.add_sub_of_le (enough r)]
  let x : ∀ r, Shape I r := fun r i => ⟨cnt r i,Nat.lt_succ_of_le
    ((single_le_sum (f := cnt r) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (sum r))⟩
  refine ⟨x,?_,?_⟩
  · intro r
    refine mem_filter.mpr ⟨mem_univ _,sum r,Nat.le_floor ?_⟩
    change ((∑ i, c i * cnt r i : ℕ) : ℝ) ≤ _
    have eq (i) : c i * cnt r i = c i * n r i := by
      by_cases e : i = j <;> simp [cnt, e, hj]
    simp_rw [eq, Nat.cast_sum,Nat.cast_mul]
    calc
      _ ≤ ∑ i, (c i : ℝ) * (p i * (r : ℝ)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound r i) (Nat.cast_nonneg _)
      _ ≤ _ := by
        simp_rw [← mul_assoc]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hp.2.2 (Nat.cast_nonneg _)
  · have tn (i) : Tendsto (fun r => (n r i : ℝ) / (r : ℝ)) atTop (nhds (p i)) :=
      (tendsto_nat_floor_mul_div_atTop (hp.1 i)).comp tendsto_natCast_atTop_atTop
    have ts := tendsto_finsetSum (univ : Finset I) (fun i _ => tn i)
    rw [hp.2.1] at ts
    have tf : Tendsto (fun r => (fill r : ℝ) / (r : ℝ)) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).sub ts
      rw [sub_self] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop 0] with r hr
      dsimp only [fill]
      rw [Nat.cast_sub (enough r),Nat.cast_sum,sub_div,div_self (by positivity),sum_div]
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun r => (cnt r i : ℝ) / (r : ℝ)) _ _
    by_cases e : i = j
    · simpa only [cnt,e,ite_true,Nat.cast_add,add_div,add_zero] using (tn i).add tf
    · simpa only [cnt,ite_eq_right e,add_zero] using tn i
end

section
variable {I : Type} [Fintype I]

theorem pow_pos_diag (x : ℕ) : 0 < x ^ x := by
  rcases x with _|x
  · simp
  · positivity

lemma mass_pos {q : I → ℕ} (hq : ∀ i, 0 < q i) {r : ℕ} {x : Shape I r}
    (h : x ∈ types I r) : 0 < mass q x := by
  have e : mass q x = Nat.multinomial univ (count x) * ∏ i, q i ^ count x i := by
    rw [mass,Nat.multinomial,count_sum.mp h]
  rw [e]
  exact mul_pos (Nat.multinomial_pos ..) (prod_pos (fun i _ => Nat.pow_pos (hq i)))

theorem ent_identity {r : ℕ} (hr : 0 < r) {q : I → ℕ} (hq : ∀ i, 0 < q i)
    {x : Shape I r} (h : x ∈ types I r) :
    (r : ℝ) * ent q (freq x) =
      Real.log ((r^r * coeffWeight q x : ℕ) : ℝ) -
      Real.log (coeffWeight (count x) x) := by
  have hrr : (r : ℝ) ≠ 0 := by positivity
  have qa : ∀ i ∈ (univ : Finset I), (q i : ℝ) ^ count x i ≠ 0 :=
    fun i _ => pow_ne_zero _ (by exact_mod_cast (hq i).ne')
  have ca : ∀ i ∈ (univ : Finset I), (count x i : ℝ) ^ count x i ≠ 0 :=
    fun i _ => by exact_mod_cast (pow_pos_diag _).ne'
  have line (m q : ℕ) :
      (r : ℝ) * ((m / (r : ℝ)) * Real.log q - (m / (r : ℝ)) * Real.log (m / (r : ℝ))) =
        m * Real.log (r : ℝ) + m * Real.log (q : ℝ) - m * Real.log (m : ℝ) := by
    by_cases z : m = 0
    · simp [z]
    rw [Real.log_div (by exact_mod_cast z : (m:ℝ) ≠ 0) hrr]
    field_simp
    ring
  unfold coeffWeight
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_mul (pow_ne_zero _ hrr) (prod_ne_zero_iff.mpr qa),Real.log_pow,
    Real.log_prod qa, Real.log_prod ca, ent, mul_sum]
  simp only [freq,line,Real.log_pow,sum_sub_distrib,sum_add_distrib]
  rw [← sum_mul, ← Nat.cast_sum, count_sum.mp h]

theorem log_sandwich {q : I → ℕ} (hq : ∀ i, 0 < q i) {r : ℕ} (hr : 0 < r)
    {x : Shape I r} (h : x ∈ types I r) :
    Real.log (mass q x) ≤ (r : ℝ) * ent q (freq x) ∧
    (r : ℝ) * ent q (freq x) ≤ Real.log (poly I r) + Real.log (mass q x) := by
  have hm : 0 < (mass q x : ℝ) := by exact_mod_cast mass_pos hq h
  have hp : 0 < (poly I r : ℝ) := by unfold poly; positivity
  have hk : 0 < (coeffWeight (count x) x : ℝ) := by
    exact_mod_cast (show 0 < coeffWeight (count x) x from prod_pos fun i _ => pow_pos_diag _)
  let v := r^r * coeffWeight q x
  have lo : (mass q x : ℝ) * coeffWeight (count x) x ≤ v :=
    by exact_mod_cast (sandwich q h).1
  have hi : (v : ℝ) ≤ (poly I r : ℝ) * ((mass q x : ℝ) * coeffWeight (count x) x) :=
    by exact_mod_cast (sandwich q h).2
  have a := Real.log_le_log (mul_pos hm hk) lo
  have b := Real.log_le_log ((mul_pos hm hk).trans_le lo) hi
  rw [Real.log_mul hm.ne' hk.ne'] at a
  rw [Real.log_mul hp.ne' (mul_pos hm hk).ne', Real.log_mul hm.ne' hk.ne'] at b
  rw [ent_identity hr hq h]
  exact ⟨le_sub_iff_add_le.mpr a,sub_le_iff_le_add.mpr (by rw [add_assoc]; exact b)⟩
end

section
variable {I : Type} [Fintype I]


theorem log_total_bounds {q c : I → ℕ} (hq : ∀ i, 0 < q i)
    {α : ℝ} (ha : 0 ≤ α) {p : I → ℝ} (hmax : IsMaxOn (ent q) (simplex c α) p)
    {r : ℕ} (hr : 0 < r) {x : Shape I r} (hx : x ∈ good c r ⌊α * (r : ℝ)⌋₊) :
    ent q (freq x) - Real.log (poly I r) / (r : ℝ) ≤
      Real.log (total c q r ⌊α * (r : ℝ)⌋₊) / (r : ℝ) ∧
    Real.log (total c q r ⌊α * (r : ℝ)⌋₊) / (r : ℝ) ≤
      ent q p + Real.log (poly I r) / (r : ℝ) := by
  let b := ⌊α * (r : ℝ)⌋₊
  obtain ⟨y,hy,hbest⟩ := exists_max_image (good c r b) (mass q) ⟨x,hx⟩
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hpoly : 0 < (poly I r : ℝ) := by unfold poly; positivity
  have hmx : 0 < (mass q x : ℝ) := by exact_mod_cast mass_pos hq (of_good hx).1
  have hmy : 0 < (mass q y : ℝ) := by exact_mod_cast mass_pos hq (of_good hy).1
  have lo : mass q x ≤ total c q r b :=
    single_le_sum (f := mass q) (fun _ _ => Nat.zero_le _) hx
  have hi : total c q r b ≤ poly I r * mass q y := by
    have hm := sum_le_card_nsmul _ _ _ hbest
    rw [nsmul_eq_mul, Nat.cast_id] at hm
    exact hm.trans (Nat.mul_le_mul_right _ (profile_card _))
  have atLeast := Real.log_le_log hmx (Nat.cast_le (α := ℝ) |>.mpr lo)
  have atMost := Real.log_le_log (hmx.trans_le (Nat.cast_le.mpr lo))
    (Nat.cast_le.mpr hi)
  rw [Nat.cast_mul, Real.log_mul hpoly.ne' hmy.ne'] at atMost
  have f := mul_le_mul_of_nonneg_left (hmax (freq_mem hr ha hy)) hrr.le
  have lower := (log_sandwich hq hr (of_good hx).1).2
  have upper := (log_sandwich hq hr (of_good hy).1).1.trans f
  change _ ≤ Real.log (total c q r b) / (r : ℝ) ∧
    Real.log (total c q r b) / (r : ℝ) ≤ _
  constructor <;> field_simp <;> linarith
end

section
variable {I : Type} [Fintype I]


open Filter

theorem poly_subexponential :
    Tendsto (fun r : ℕ => Real.log (poly I r) / (r : ℝ)) atTop (nhds 0) := by
  have t : Tendsto (fun r : ℕ => Real.log (↑(r+1 : ℕ)) / (↑(r+1 : ℕ) : ℝ))
      atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have u := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have v := (t.mul u).const_mul (Fintype.card I : ℝ)
  rw [zero_mul,mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [poly,Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  field_simp

theorem rate {q c : I → ℕ} (hq : ∀ i, 0 < q i)
    (j : I) (hj : c j = 0) {α : ℝ} (ha : 0 ≤ α)
    {p : I → ℝ} (hp : p ∈ simplex c α) (hmax : IsMaxOn (ent q) (simplex c α) p) :
    Tendsto (fun r : ℕ => Real.log (total c q r ⌊α * (r : ℝ)⌋₊) / (r : ℝ))
      atTop (nhds (ent q p)) := by
  obtain ⟨x,hx,tx⟩ := approximate j hj hp
  have hl := ((ent_cont q).continuousAt.tendsto.comp tx).sub (poly_subexponential (I := I))
  have hu := (tendsto_const_nhds (x := ent q p)).add (poly_subexponential (I := I))
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact (log_total_bounds hq ha hmax hr (hx r)).1
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact (log_total_bounds hq ha hmax hr (hx r)).2
end

end SchubertBudget
end

open SchubertBudget Finset

theorem Conjectures.LanglandsBridges.SchubertPairBudgetEntropy : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (c q : I → ℕ) (d : ℕ),
      Function.Injective c → (∀ i, 0 < q i) →
      (∃ i, c i = 0) → 1 < d → (∑ i, q i) = d ^ 2 →
      let P := fun r : ℕ => I → Fin (r+1)
      let cost := fun (r : ℕ) (x : P r) => ∑ i, c i * (x i).val
      let D := fun (r : ℕ) (x : P r) =>
        (Nat.factorial r / ∏ i, Nat.factorial (x i).val) *
          ∏ i, q i ^ (x i).val
      let good := fun r b : ℕ =>
        (Finset.univ : Finset (P r)).filter (fun x =>
          (∑ i, (x i).val) = r ∧ cost r x ≤ b)
      let total := fun r b : ℕ => ∑ x ∈ good r b, D r x
      let simplex := fun (α : ℝ) => {p : I → ℝ |
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, (c i : ℝ) * p i) ≤ α}
      let entropy := fun p : I → ℝ =>
        ∑ i, if 0 < p i then p i * Real.log ((q i : ℝ) / p i) else 0
      (∀ (E : Type) [Field E] (r b t C a e h l : ℕ), 1 ≤ r →
        let V := fun n : ℕ => Fin n → E
        ∀ (source : V a →ₗ[E] V e) (proper : V a →ₗ[E] V (t * d ^ (2*r+1)))
          (openMap : V e →ₗ[E] V h)
          (proj : P r → (V (t * d ^ (2*r+1)) →ₗ[E] V l))
          (compare : P r → (V h →ₗ[E] V l)),
          (∀ x ∈ good r b, (proj x).comp proper =
            (compare x).comp (openMap.comp source)) →
          (∀ x ∈ good r b, t * d * D r x ≤ (r+1) ^ C *
            Module.finrank E ↥(LinearMap.range ((proj x).comp proper))) →
          t * d * total r b ≤ (r+1) ^ (C + Fintype.card I) *
            Module.finrank E ↥(LinearMap.range openMap)) ∧
      (∀ r b : ℕ, ((∀ i, r * c i ≤ b) → total r b = d ^ (2*r))) ∧
      (∀ α : ℝ, 0 ≤ α →
        ∃ L : ℝ, IsGreatest (entropy '' simplex α) L ∧
          (0 < α → 0 < L) ∧
          Filter.Tendsto
            (fun r : ℕ => Real.log (total r ⌊α * (r : ℝ)⌋₊ : ℝ) / (r : ℝ))
            Filter.atTop (nhds L))) := by
  classical
  intro I _ c q d _ hq hz hd hs P cost D G T S H
  obtain ⟨j,hj⟩ := hz
  refine ⟨?_,full_budget c q d hs,?_⟩
  · intro E _ r b t C a e h l _ V source proper openMap proj compare agree localRank
    let R := Module.finrank E ↥(LinearMap.range openMap)
    have one (x) (hx : x ∈ G r b) : t * d * D r x ≤ (r+1)^C * R := by
      apply (localRank x hx).trans
      rw [agree x hx,LinearMap.range_comp]
      exact Nat.mul_le_mul_left _ ((Submodule.finrank_map_le _ _).trans
        (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)))
    change t * d * (∑ x ∈ G r b, D r x) ≤ (r+1)^(C + Fintype.card I) * R
    rw [mul_sum]
    have bound := Finset.sum_le_card_nsmul _ _ _ one
    rw [nsmul_eq_mul, Nat.cast_id] at bound
    apply bound.trans
    apply (Nat.mul_le_mul_right _ (profile_card (G r b))).trans
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  · intro α ha
    obtain ⟨p,hp,hmax⟩ := (compact c α).exists_isMaxOn (feasible j hj ha)
      (ent_cont q).continuousOn
    refine ⟨ent q p,⟨⟨p,hp,(ent_eq hq p hp.1).symm⟩,?_⟩,?_,rate hq j hj ha hp hmax⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (ent_eq hq x hx.1).symm.le.trans (hmax hx)
    · intro hα
      obtain ⟨x,hx,hpos⟩ := ent_pos hq j hj hd hs hα
      exact hpos.trans_le (hmax hx)