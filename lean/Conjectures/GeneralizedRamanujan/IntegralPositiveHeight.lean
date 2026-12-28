import Mathlib

set_option maxHeartbeats 2800000 in
theorem Conjectures.GeneralizedRamanujan.IntegralPositiveHeight : (by
  classical
  exact ∀ (r : ℕ) (S : Finset (Fin r → ℤ)),
    (∀ l : List (Fin r → ℤ), l ≠ [] → (∀ x ∈ l, x ∈ S) → l.sum ≠ 0) →
    ∃ H : (Fin r → ℤ) →+ ℤ, ∀ x ∈ S, 0 < H x) := by
  classical
  intro r S h
  let P := fun x : Fin r → ℤ => ∃ l : List (Fin r → ℤ), l ≠ [] ∧ (∀ y ∈ l, y ∈ S) ∧ l.sum = x
  have add : ∀ x y, P x → P y → P (x+y) := by
    rintro x y ⟨a,na,ha,rfl⟩ ⟨b,_,hb,rfl⟩
    refine ⟨a++b,by simp [na],?_,List.sum_append⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (ha z) (hb z)
  have mul (x) (hx : P x) (n : ℤ) (hn : 0 < n) : P (n • x) := by
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    rw [natCast_zsmul]
    induction k with
    | zero => simp at hn
    | succ k ih =>
      by_cases e : k = 0
      · simpa [e] using hx
      rw [succ_nsmul]
      exact add _ _ (ih (by omega)) hx
  have aux (t : Finset (Fin r)) : ∀ T : Finset (Fin r → ℤ),
      (∀ x ∈ T, P x ∧ ∀ j ∉ t, x j = 0) →
      ∃ H : (Fin r → ℤ) →+ ℤ, ∀ x ∈ T, 0 < H x := by
    induction t using Finset.induction_on with
    | empty =>
      intro T ht
      refine ⟨0,?_⟩
      intro x hx
      obtain ⟨⟨l,ne,hl,e⟩,z⟩ := ht x hx
      exact False.elim (h l ne hl (e.trans (funext fun j => z j (by simp))))
    | @insert i t ni ih =>
      intro T ht
      let f := Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i
      let A := T.filter (fun x => 0 < x i)
      let B := T.filter (fun x => x i < 0)
      let e := fun p : (Fin r → ℤ) × (Fin r → ℤ) =>
        (-p.2 i) • p.1 + (p.1 i) • p.2
      let U := T.filter (fun x => x i = 0) ∪ (A ×ˢ B).image e
      obtain ⟨F,hF⟩ := ih U (by
        intro z hz
        rcases Finset.mem_union.mp hz with z0|z1
        · obtain ⟨zt,zi⟩ := Finset.mem_filter.mp z0
          refine ⟨(ht z zt).1,?_⟩
          intro j nj
          by_cases hji : j = i
          · rwa [hji]
          exact (ht z zt).2 j (by simp [hji,nj])
        obtain ⟨⟨x,y⟩,m,rfl⟩ := Finset.mem_image.mp z1
        obtain ⟨a,b⟩ := Finset.mem_product.mp m
        obtain ⟨xt,xi⟩ := Finset.mem_filter.mp a
        obtain ⟨yt,yi⟩ := Finset.mem_filter.mp b
        refine ⟨add _ _ (mul _ (ht x xt).1 _ (neg_pos.mpr yi)) (mul _ (ht y yt).1 _ xi),?_⟩
        intro j nj
        by_cases hji : j = i
        · simp [e,hji]; ring
        have z : j ∉ insert i t := by simp [hji,nj]
        simp [e,(ht x xt).2 j z,(ht y yt).2 j z])
      have zero (x) (hx : x ∈ T) (xi : x i = 0) : 0 < F x :=
        hF _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,xi⟩))
      have bd (g : (Fin r → ℤ) →+ ℤ) : ∃ N : ℤ, 0 < N ∧ ∀ x ∈ T, |g x| < N := by
        refine ⟨(∑ y ∈ T, |g y|)+1,by positivity,?_⟩
        intro x hx
        exact lt_of_le_of_lt (Finset.single_le_sum (fun y _ => abs_nonneg (g y)) hx) (lt_add_one _)
      by_cases ha : A.Nonempty
      · obtain ⟨p,hp,lo⟩ := Finset.exists_min_image A (fun x => (F x : ℚ) / (x i : ℚ)) ha
        have pi := (Finset.mem_filter.mp hp).2
        obtain ⟨N,pos,hn⟩ := bd f
        refine ⟨N • (p i • F - F p • f) + f,?_⟩
        intro x hx
        change 0 < N * (p i * F x - F p * x i) + x i
        rcases lt_trichotomy (x i) 0 with neg|eq|po
        · have h1 := hF (e (p,x)) (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(p,x),Finset.mem_product.mpr ⟨hp,Finset.mem_filter.mpr ⟨hx,neg⟩⟩,rfl⟩))
          simp only [e,map_add,map_zsmul,smul_eq_mul] at h1
          have h2 : 1 ≤ p i * F x - F p * x i := by
            have h3 : 0 < p i * F x - F p * x i := by linarith
            omega
          have b : |x i| < N := hn x hx
          nlinarith [neg_le_abs (x i)]
        · have h0 := zero x hx eq
          rw [eq,mul_zero,sub_zero,add_zero]
          exact mul_pos pos (mul_pos pi h0)
        · have h1 := (div_le_div_iff₀ (by exact_mod_cast pi : 0 < (p i : ℚ))
              (by exact_mod_cast po : 0 < (x i : ℚ))).mp (lo x (Finset.mem_filter.mpr ⟨hx,po⟩))
          have h2 : F p * x i ≤ F x * p i := by exact_mod_cast h1
          exact add_pos_of_nonneg_of_pos (mul_nonneg pos.le (by linarith)) po
      · obtain ⟨N,pos,hn⟩ := bd F
        refine ⟨F - N • f,?_⟩
        intro x hx
        change 0 < F x - N * x i
        have le : x i ≤ 0 := le_of_not_gt fun g => ha ⟨x,Finset.mem_filter.mpr ⟨hx,g⟩⟩
        rcases le.eq_or_lt with z|neg
        · simpa [z] using zero x hx z
        have h1 := hn x hx
        have h2 : x i ≤ -1 := by omega
        nlinarith [neg_le_abs (F x)]
  exact aux Finset.univ S (fun x hx => ⟨⟨[x],by simp,by simpa using hx,by simp⟩,by simp⟩)
