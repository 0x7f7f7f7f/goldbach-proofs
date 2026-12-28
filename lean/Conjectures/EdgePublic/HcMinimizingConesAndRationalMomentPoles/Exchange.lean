import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs

noncomputable section
open scoped Classical
namespace ConeGF
variable {r : ℕ}

private theorem many_geom (t : ℝ) (ht : 0 ≤ t) (hlt : t < 1) :
    Summable (fun x : N r => ∏ i, t^(x i)) := by
  refine summable_of_sum_le (fun x => Finset.prod_nonneg fun i _ => pow_nonneg ht _)
    (c := ∏ _i : Fin r, (1-t)⁻¹) fun s => ?_
  let u := fun i : Fin r => s.image (fun x => x i)
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset u, ∏ i, t^(x i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun x hx => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hx
      · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg ht _
    _ = ∏ i, ∑ j ∈ u i, t^j := (Finset.prod_univ_sum u (fun _ j => t^j)).symm
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg ht _) ?_
      intro i _
      have h := hasSum_geometric_of_lt_one ht hlt
      exact (h.summable.sum_le_tsum (u i) (fun _ _ => pow_nonneg ht _)).trans_eq h.tsum_eq

private def cost {q D : ℕ} (w : N r) (s : ℝ) (y n : N r) :=
  if face w n ∧ n ≤ y then (q:ℝ)^(s * L w D (X n)) else 0

private theorem gap_le {q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (w y n : N r) (hn : n ≤ y) {b s : ℝ} (_hb : 0 < b) (hs : b ≤ s) :
    (q:ℝ)^(s * L w D (X n)) ≤
      (∏ i, ((q:ℝ)^(-b/D))^(w i * (y i - n i))) * (q:ℝ)^(s * L w D (X y)) := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have pos := zero_lt_one.trans hp
  rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  have he : ((∑ i, w i * (y i - n i) : ℕ) : ℝ) =
      (∑ i, (w i : ℝ) * (y i : ℝ)) - ∑ i, (w i : ℝ) * (n i : ℝ) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, Nat.cast_sub (hn i), mul_sub]
  have h0 := (Nat.cast_nonneg (α := ℝ) (∑ i, w i * (y i - n i))).trans he.le
  unfold L X
  rw [he]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) h0]

private theorem box_cst {q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D)
    (w : N r) {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℝ, b ≤ s → ∀ y : N r,
      Summable (cost (q:=q) (D:=D) w s y) ∧
      (q:ℝ)^(s * L w D (X y)) ≤ ∑' n, cost (q:=q) (D:=D) w s y n ∧
      (∑' n, cost (q:=q) (D:=D) w s y n) ≤ K * (q:ℝ)^(s * L w D (X y)) := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  let t := (q:ℝ)^(-b/D)
  have ht : 0 ≤ t := by unfold t; positivity
  have hlt : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (div_neg_of_neg_of_pos (neg_neg_of_pos hb) hd)
  let g := fun x : N r => ∏ i, t^(x i)
  have hsum : Summable g := many_geom t ht hlt
  have hg : ∀ x, 0 ≤ g x := fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg ht _
  refine ⟨∑' x, g x, ?_, ?_⟩
  · simpa [g] using hsum.le_tsum 0 (fun x _ => hg x)
  intro s hs y
  let f := cost (q:=q) (D:=D) w s y
  have hf : Summable f := by
    refine summable_of_ne_finset_zero (s := Finset.Iic y) ?_
    intro n hn
    simp only [Finset.mem_Iic] at hn
    simp [f, cost, hn]
  refine ⟨hf, ?_, hf.tsum_le_of_sum_le ?_⟩
  · let n : N r := fun i => if w i = 0 then 0 else y i
    have hn : face w n := fun i hi => by simp [n,hi]
    have hy : n ≤ y := by intro i; simp [n]; split <;> simp
    have hl : L w D (X n) = L w D (X y) := by
      unfold L
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : w i = 0 <;> simp [X,n,h]
    have hnn (m : N r) : 0 ≤ f m := by unfold f cost; split <;> positivity
    simpa [f,cost,hn,hy,hl] using hf.le_tsum n (fun m _ => hnn m)
  intro S
  let T := S.filter fun n => face w n ∧ n ≤ y
  let d : N r → N r := fun n i => w i * (y i - n i)
  have hj : Set.InjOn d ↑T := by
    intro x hx z hz h
    obtain ⟨hx1,hx2⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hz1,hz2⟩ := (Finset.mem_filter.mp hz).2
    funext i
    by_cases hwi : w i = 0
    · rw [hx1 i hwi,hz1 i hwi]
    have he := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hwi) (congrFun h i)
    have hx3 : x i ≤ y i := hx2 i
    have hz3 : z i ≤ y i := hz2 i
    change y i - x i = y i - z i at he
    omega
  let u := (q:ℝ)^(s * L w D (X y))
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    ∑ n ∈ S, f n = ∑ n ∈ T, f n := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (by
        intro n hn hn'
        unfold f cost
        exact ite_eq_right fun h => hn' (Finset.mem_filter.mpr ⟨hn,h⟩))
    _ ≤ ∑ n ∈ T.image d, g n * u := by
      rw [Finset.sum_image hj]
      refine Finset.sum_le_sum fun n hn => ?_
      have hy := (Finset.mem_filter.mp hn).2
      unfold f cost
      rw [ite_eq_left hy]
      exact gap_le hq hD w y n hy.2 hb hs
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ (fun n _ => hg n)) hu


theorem exchange {r q D : ℕ} (hq : 2 ≤ q) (hD : 0 < D) (w : N r) (μ : N r → ℝ)
    (hμ : ∀ n, 0 ≤ μ n) (hm : HasSum μ 1) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℝ, b ≤ s →
      let f := fun n : N r => if face w n then tail μ n * (q:ℝ)^(s * L w D (X n)) else 0
      Summable f → Summable (moment w D q μ s) ∧ (∑' n, moment w D q μ s n) ≤ ∑' n, f n ∧
        (∑' n, f n) ≤ K * ∑' n, moment w D q μ s n := by
  obtain ⟨K, hK, h⟩ := box_cst hq hD w hb
  refine ⟨K,hK,?_⟩
  intro s hs f hf
  let g (n y : N r) := μ y * cost (q:=q) (D:=D) w s y n
  have gnn (n y : N r) : 0 ≤ g n y := by
    apply mul_nonneg (hμ y)
    unfold cost
    split <;> positivity
  have ge (n : N r) : ∑' y, g n y = f n := by
    by_cases hn : face w n
    · simp only [f, hn, ↓reduceIte, tail, ← tsum_mul_right]
      apply tsum_congr
      intro y
      by_cases hny : n ≤ y <;> simp [g,cost,hn,hny]
    · simp [g,cost,hn,f]
  have hg : Summable (Function.uncurry g) := by
    rw [summable_prod_of_nonneg (f := Function.uncurry g) (fun a => gnn a.1 a.2)]
    constructor
    · intro n
      by_cases hn : face w n
      · have ha := (hm.summable.indicator {y : N r | n ≤ y}).mul_right
          ((q:ℝ)^(s * L w D (X n)))
        apply ha.congr
        intro y
        by_cases hny : n ≤ y <;> simp [g,cost,hn,Set.indicator,hny]
      · simp [Function.uncurry,g,cost,hn]
    · exact hf.congr (fun n => (ge n).symm)
  have hg' := (summable_prod_of_nonneg (f := fun u : N r × N r => g u.2 u.1)
    (fun a => gnn a.2 a.1)).mp hg.prod_symm
  have he : (∑' n, f n) = ∑' y, ∑' n, g n y := by
    simp_rw [← ge]
    exact hg.tsum_comm.symm
  have hlo (y : N r) : moment w D q μ s y ≤ ∑' n, g n y := by
    simp only [g,moment,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h s hs y).2.1 (hμ y)
  have hmom := hg'.2.of_nonneg_of_le (fun y => mul_nonneg (hμ y)
    (Real.rpow_nonneg (Nat.cast_nonneg q) (s * L w D (X y)))) hlo
  rw [he]
  refine ⟨hmom, hmom.tsum_le_tsum hlo hg'.2, ?_⟩
  rw [← tsum_mul_left]
  refine hg'.2.tsum_le_tsum ?_ (hmom.mul_left K)
  intro y
  change (∑' n, g n y) ≤ K * (μ y * _)
  simp only [g, tsum_mul_left]
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h s hs y).2.2 (hμ y)

end ConeGF
