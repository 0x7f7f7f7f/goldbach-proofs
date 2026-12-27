import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Remainder

noncomputable section
namespace B12P.Core
open Finset

def ratio (n d : ℕ) : ℝ := (Nat.gcd n d : ℝ) / d
lemma ratio_nn (n d : ℕ) : 0 ≤ ratio n d := by unfold ratio; positivity

lemma ratio_mul {n : ℕ} (hn : 1 ≤ n) (d j : ℕ) :
    ratio n (d * j) ≤ ratio n d * ratio n j := by
  have hd := Nat.gcd_dvd_right n (d * j)
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hleft := Nat.gcd_dvd_left n (d * j)
  rw [he] at hleft
  have hu' := Nat.dvd_gcd ((dvd_mul_right _ _).trans hleft) hu
  have hv' := Nat.dvd_gcd ((dvd_mul_left _ _).trans hleft) hv
  have hu'' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d hn) hu'
  have hv'' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left j hn) hv'
  rw [ratio,ratio,ratio,he,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul hu'' hv'') (by positivity)

lemma ratio_sum {n B : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) :
    ∑ d ∈ Icc 1 B, ratio n d ≤ T n ^ 2 := by
  let f := fun d : ℕ => (Nat.gcd n d, d / Nat.gcd n d)
  let g := fun p : ℕ × ℕ => 1 / (p.2 : ℝ)
  have hinj : Set.InjOn f ↑(Icc 1 B) := by
    intro a _ b _ h
    have hm := congrArg (fun p : ℕ × ℕ => p.1 * p.2) h
    simpa only [f,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] using hm
  have hsub : (Icc 1 B).image f ⊆ (n.divisors ×ˢ Icc 1 n) := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨hd1,hdB⟩ := mem_Icc.mp hd
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n d,by omega⟩,?_⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_left d hn),(Nat.div_le_self _ _).trans (hdB.trans hB)⟩
  calc
    _ = ∑ p ∈ (Icc 1 B).image f, g p := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro d _
      have hg := Nat.gcd_pos_of_pos_left d hn
      simp only [f,g,ratio]
      rw [Nat.cast_div (Nat.gcd_dvd_right n d) (by positivity),one_div,inv_div]
    _ ≤ ∑ p ∈ n.divisors ×ˢ Icc 1 n, g p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by unfold g; positivity)
    _ = tau n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) := by
      rw [sum_product]
      unfold g tau
      simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul (tau_T le_rfl) ((harmonic (le_refl n)).trans (J_T n))
        (sum_nonneg fun _ _ => by positivity) (T_pos n).le

lemma ratio_double {n B : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) :
    ∑ j ∈ Icc 1 (P₀ n), ∑ d ∈ Icc 1 B, ratio n (d * j) ≤ T n ^ 4 := by
  calc
    _ ≤ ∑ j ∈ Icc 1 (P₀ n), ∑ d ∈ Icc 1 B, ratio n d * ratio n j :=
      sum_le_sum fun j _ => sum_le_sum fun d _ => ratio_mul hn d j
    _ = (∑ d ∈ Icc 1 B, ratio n d) * ∑ j ∈ Icc 1 (P₀ n), ratio n j := by
      simp only [← sum_mul,← mul_sum]
    _ ≤ T n ^ 2 * T n ^ 2 :=
      mul_le_mul (ratio_sum hn hB) (ratio_sum hn (P_n hn))
        (sum_nonneg fun _ _ => ratio_nn _ _) (sq_nonneg _)
    _ = _ := by ring

lemma cost_sum {n B : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) (B' : ℕ) :
    ∑ j ∈ Icc 1 (P₀ n), ∑ d ∈ Icc 1 B, apCost n B' (d*j) ≤
      (n : ℝ) / S n * T n ^ 4 + ((B : ℝ) * P₀ n) * extra n B' := by
  have hS := S_pos n
  have he (k : ℕ) : apCost n B' k = (n : ℝ) / S n * ratio n k + extra n B' := by
    rw [apCost_eq]
    unfold mainCost ratio
    ring
  simp only [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add (mul_le_mul_of_nonneg_left (ratio_double hn hB) (by positivity))
    (le_of_eq (by ring))

def APbound (n B : ℕ) (f : ℕ → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ q X : ℕ, 0 < q → q ≤ n → X ≤ n →
    |AP n q X f| ≤ C * T n ^ 40 * apCost n B q

def reflected (n : ℕ) (f : ℕ → ℝ) (m : ℕ) := f (n-m)

lemma reflect_dvd {m n : ℕ} (hm : m ≤ n) (q : ℕ) :
    (n - m) % q = n % q ↔ q ∣ m := by
  change n - m ≡ n [MOD q] ↔ q ∣ m
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply Nat.ModEq.add_left_cancel' (n-m)
    rw [Nat.sub_add_cancel hm,add_zero]
    exact h.symm
  · intro h
    have he := h.add_left (n-m)
    rw [Nat.sub_add_cancel hm,add_zero] at he
    exact he.symm

lemma reflect_lin {n X : ℕ} (hX : X ≤ n) (q : ℕ) (f : ℕ → ℝ) :
    lin X (reflected n f) (hit q) =
      (∑ y ∈ range n, residue n q y * f y) -
        (∑ y ∈ range (n-X), residue n q y * f y) := by
  rw [← sum_sdiff_eq_sub (range_mono (Nat.sub_le n X))]
  have he : range (X+1) = insert 0 (Icc 1 X) := by
    ext m
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [lin,he,sum_insert (by simp)]
  have hz : hit q 0 = 0 := by simp [hit]
  rw [hz,mul_zero,zero_add]
  apply sum_bij (fun m _ => n-m)
  · intro m hm
    simp only [mem_sdiff,mem_range,mem_Icc] at *
    omega
  · intro m hm m' hm' heq
    simp only [mem_Icc] at hm hm'
    omega
  · intro y hy
    simp only [mem_sdiff,mem_range] at hy
    exact ⟨n-y,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro m hm
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hmn := (mem_Icc.mp hm).2.trans hX
    simp only [reflected,hit,hm0,true_and,residue,reflect_dvd hmn,mul_comm]

lemma reflect_est {n B' q X : ℕ} {f : ℕ → ℝ} {C : ℝ} (hp : APbound n B' f C)
    (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) :
    |lin X (reflected n f) (hit q)| ≤ 2 * C * T n ^ 40 * apCost n B' q := by
  have hc := hp.1
  have ha := apCost_nn n B' q
  have h (y : ℕ) (hy : y ≤ n) :
      |∑ i ∈ range y, residue n q i * f i| ≤ C * T n ^ 40 * apCost n B' q := by
    cases y with
    | zero => rw [range_zero,sum_empty,abs_zero]; positivity
    | succ y =>
      rw [← lin,lin_AP]
      exact hp.2 q y hq hqn (by omega)
  rw [reflect_lin hX]
  exact (abs_sub _ _).trans ((add_le_add (h n le_rfl) (h _ (Nat.sub_le _ _))).trans_eq (by ring))

def rowCost (n B B' : ℕ) (C : ℝ) (j : ℕ) :=
  2 * C * T n ^ 40 * (∑ d ∈ Icc 1 B, apCost n B' (d*j))

lemma row_nn {C : ℝ} (hc : 1 ≤ C) (n B B' j : ℕ) : 0 ≤ rowCost n B B' C j :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => apCost_nn _ _ _)

lemma reflect_proj {n B B' : ℕ} {f : ℕ → ℝ} {C : ℝ} (hp : APbound n B' f C)
    (hn : 1 ≤ n) (hB : B ≤ B₂ n) (j : ℕ) (hj : j ∈ Icc 1 (P₀ n))
    (b : ℕ) (hb : b ≤ B) (X : ℕ) (hX : X ≤ n) :
    |lin X (reflected n f) (proj n b j)| ≤ rowCost n B B' C j := by
  have hc := hp.1
  have hsub : Ioc (U n) b ⊆ Icc 1 B := by
    intro d hd
    obtain ⟨hd1,hdb⟩ := mem_Ioc.mp hd
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt hd1,hdb.trans hb⟩
  rw [lin_proj,rowCost,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg (by positivity) (apCost_nn _ _ _))))
  apply sum_le_sum
  intro d hd
  obtain ⟨hd1,hdB⟩ := mem_Icc.mp (hsub hd)
  obtain ⟨hj1,hjP⟩ := mem_Icc.mp hj
  have hq : d * j ≤ n := (Nat.mul_le_mul hdB hjP).trans (BP_le hn hB)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Gcd.mu_bound _)).trans
    (reflect_est hp (Nat.mul_pos hd1 hj1) hq hX)

end B12P.Core
