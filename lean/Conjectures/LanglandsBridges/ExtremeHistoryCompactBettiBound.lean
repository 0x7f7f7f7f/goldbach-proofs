import Mathlib

theorem Conjectures.LanglandsBridges.ExtremeHistoryCompactBettiBound : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (m N : ℕ),
      let W := Fin m → Bool × Bool
      let V := fun n : ℕ => Fin n → k
      let B := ℤ →₀ ℕ
      let total := fun b : B => b.sum (fun _ t => t)
      ∀ (h : B) (stratum cap full : Fin N → B) (part : W → B)
        (index : Fin N → Option W) (f : ℕ → B),
        (∀ i j w, (index i = some w → index j = some w → i = j)) →
        (∀ i w, (index i = some w → stratum i = part w)) →
        (∀ i, full i = 0) →
        (∀ i, (index i = none → cap i = 0)) →
        (∀ (i : Fin N) (j : ℤ),
          ∃ (δ : V (cap i (j-1)) →ₗ[k] V (stratum i j))
            (res : V (stratum i j) →ₗ[k] V (full i j)),
            LinearMap.range δ = LinearMap.ker res) →
        f 0 = 0 →
        (∀ (i : Fin N) (j : ℤ),
          ∃ (a : V (stratum i j) →ₗ[k] V (f (i.val+1) j))
            (b : V (f (i.val+1) j) →ₗ[k] V (f i.val j)),
            LinearMap.range a = LinearMap.ker b) →
        (∀ j : ℤ, ∃ u : (V (h j) × V (h (j-1))) →ₗ[k] V (f N (j+1)),
          Function.Injective u) →
        (∀ i, (index i = none → stratum i = 0)) ∧
        (Finset.univ.filter (fun i => stratum i ≠ 0)).card ≤ 4 ^ m ∧
        (∀ j : ℤ, h j + h (j-1) ≤ f N (j+1) ∧
          f N (j+1) ≤ ∑ w : W, part w (j+1)) ∧
        2 * total h ≤ total (f N) ∧
        total (f N) ≤ (∑ w : W, total (part w)) ∧
        2 * total h ≤ (∑ w : W, total (part w))) := by
  classical
  intro k _ _ m N W V B total h s cap full part ind f hi hp hf hc hex h0 hs hu
  have rk {a b c : ℕ} (u : V a →ₗ[k] V b) (v : V b →ₗ[k] V c)
      (e : LinearMap.range u = LinearMap.ker v) : b ≤ a+c := by
    have p := u.finrank_range_le
    have q := (LinearMap.range v).finrank_le
    have z := v.finrank_range_add_finrank_ker
    rw [← e] at z
    simp only [V, Module.finrank_pi, Fintype.card_fin] at p q z
    omega
  have hz (i) (e : ind i = none) : s i = 0 := by
    ext j
    obtain ⟨d,r,eq⟩ := hex i j
    have l := rk d r eq
    simpa [B,hc i e,hf i] using l
  let U := Finset.univ.filter fun i => s i ≠ 0
  have ex (i) (hi' : i ∈ U) : ∃ w, ind i = some w := by
    cases e : ind i with
    | none => exact ((Finset.mem_filter.mp hi').2 (hz i e)).elim
    | some w => exact ⟨w,rfl⟩
  let g := fun i => (ind i).getD (fun _ => (false,false))
  have he i (h' : i ∈ U) : ind i = some (g i) := by
    obtain ⟨w,e⟩ := ex i h'
    simp [g,e]
  have gi : Set.InjOn g ↑U := by
    intro i e j r h'
    exact hi i j (g j) ((he i e).trans (congrArg some h')) (he j r)
  have cu : U.card ≤ 4^m := by
    rw [← Finset.card_image_of_injOn gi]
    simpa [W,Fintype.card_fun] using (Finset.card_le_univ (U.image g))
  have lo j : h j + h (j-1) ≤ f N (j+1) := by
    obtain ⟨u,inj⟩ := hu j
    simpa [V,Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj
  have up (j : ℤ) : f N j ≤ ∑ w : W, part w j := by
    let a := fun r i => if (i : Fin N).val < r then s i j else 0
    have sb : ∀ r, r ≤ N → f r j ≤ ∑ i, a r i := by
      intro r
      induction r with
      | zero => simp [B,h0]
      | succ r ih =>
        intro hr
        let b : Fin N := ⟨r,hr⟩
        obtain ⟨u,v,eq⟩ := hs b j
        have step : f (r+1) j ≤ s b j + f r j := rk u v eq
        have ea : a (r+1) = fun i => (if b = i then s b j else 0) + a r i := by
          funext i
          by_cases e : b = i
          · subst i; simp [a,b]
          have ne : i.val ≠ r := fun ht => e (Fin.ext ht.symm)
          simp [a,e,show i.val < r+1 ↔ i.val < r by omega]
        rw [ea,Finset.sum_add_distrib]
        simpa using (step.trans (Nat.add_le_add_left (ih (by omega)) (s b j)))
    have sx : f N j ≤ ∑ i ∈ U, s i j := by
      have eq : (∑ i ∈ U, s i j) = ∑ i, s i j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hn
        simp [U] at hn
        simp [B,hn]
      rw [eq]
      simpa [a] using sb N le_rfl
    refine sx.trans ?_
    calc
      _ = ∑ w ∈ U.image g, part w j := by
        rw [Finset.sum_image gi]
        exact Finset.sum_congr rfl fun i h' => by rw [hp i _ (he i h')]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have limit (b : B) (A : Finset ℤ) : (∑ j ∈ A, b j) ≤ total b := by
    calc
      _ = ∑ j ∈ A ∩ b.support, b j := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro i hi' hn
        by_contra e
        exact hn (Finset.mem_inter.mpr ⟨hi',Finsupp.mem_support_iff.mpr e⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have low : 2 * total h ≤ total (f N) := by
    let A := h.support ∪ h.support.image (fun i => i+1)
    have sl : total h ≤ ∑ i ∈ A, h i := Finset.sum_le_sum_of_subset Finset.subset_union_left
    have sr : total h ≤ ∑ i ∈ A, h (i-1) := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := h.support.image (fun i => i+1)) Finset.subset_union_right)
      rw [Finset.sum_image (by intro i _ j _ e; simpa using e)]
      simp [total,Finsupp.sum]
    rw [two_mul]
    refine (Nat.add_le_add sl sr).trans ?_
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (fun i _ => lo i)).trans ?_
    have z := limit (f N) (A.image fun i => i+1)
    rwa [Finset.sum_image (by intro i _ j _ e; simpa using e)] at z
  have high : total (f N) ≤ ∑ w, total (part w) := by
    refine le_trans (Finset.sum_le_sum (s := (f N).support) (fun j _ => up j)) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => limit _ _
  exact ⟨hz,cu,fun j => ⟨lo j,up _⟩,low,high,low.trans high⟩
