import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.Liuxiv.CoadjointLeviValuation : (∀ (k : Type) [Field k] (r l m : ℕ),
  let I := Fin r
  let J := Fin l
  let U := Fin m
  let O := PowerSeries k
  let c := PowerSeries.constantCoeff (R := k)
  let X := PowerSeries.X (R := k)
  ∀ (β : J → I → ℤ) (s : I → J) (t : J) (ν : I → ℤ),
    let h := fun j => ∑ i, β j i
    let d := fun j => ∑ i, β j i * ν i
    let H := -h t
    (∀ i, β (s i) = Pi.single i 1) →
    (∀ j, h j = 1 → ∃ i, j = s i) →
    (∀ j, (∀ i, 0 ≤ β j i) ∨ (∀ i, β j i ≤ 0)) →
    0 < H → (∀ j, j ≠ t → h t < h j) →
    (∀ i, 0 ≤ ν i) →
    ∀ (A : J → O) (g : Matrix J J O) (w : Equiv.Perm J)
      (L W R D : Matrix J J k),
      let lower := fun M : Matrix J J k =>
        (∀ i j, M i j ≠ 0 → i = j ∨ h i < h j ∨ (h i = 0 ∧ h j = 0)) ∧
        (∀ i, h i ≠ 0 → M i i ≠ 0)
      (∀ j, c (A j) ≠ 0 ↔ h j = 1) →
      PowerSeries.order (A t) = 1 →
      lower L → lower R →
      (∀ j, h j = 0 ↔ h (w j) = 0) →
      (∀ j, h (w.symm j) = ∑ i, β j i * h (w.symm (s i))) →
      (∀ i j, h j ≠ 0 → (W i j ≠ 0 ↔ i = w j)) →
      (∀ i j, h j = 0 → W i j ≠ 0 → h i = 0) →
      g.map c = L * W * R →
      g.map (PowerSeries.coeff 1) = D * g.map c →
      (∀ i j, H < h i - h j → D i j = 0) →
      ∀ (F : U → O) (E : Matrix U J O),
        let B := Matrix.vecMul A g
        let Y := Matrix.vecMul F E
        (∀ j, X ^ (-d j).toNat * Y j = X ^ (d j).toNat * B j) →
        let f := fun i => c (F i)
        (∃ j, h j ≠ 0 ∧ c (Y j) ≠ 0) ∧
        ((∀ i, c (Y (s i)) = 0) → (∀ j, h j < 0 → c (B j) = 0) →
          PowerSeries.order (B t) = 1 ∧ 1 + d t ≤ 1 - H ∧ 1 - H ≤ 0 ∧ c (Y t) ≠ 0) ∧
        f ≠ 0 ∧
        ∀ (P : Matrix U U k) (S : Finset U) (b : Submodule k (U → k)),
          IsUnit P →
          (∀ x ∈ b, ∑ i, Matrix.vecMul f P i * x i = 0) →
          (∀ y : U → k, ∃ x ∈ b, ∀ i, i ∉ S → x i = y i) →
          ∃ i ∈ S, Matrix.vecMul f P i ≠ 0) := by
  classical
  intro k inst r l m I J U O c X β s t ν h d H hs _ sign hH least hn
  intro A g w L W R D lower ha hat hL hR hw hwlin hW hW0 hg hg1 hD
  intro F E B Y transfer f
  have ht : h t < 0 := neg_pos.mp hH
  have simple (i : I) : h (s i) = 1 := by
    simp [h, hs, Pi.single_apply]
  have nonpos (j : J) (hj : h j < 0) : ∀ i, β j i ≤ 0 := by
    rcases sign j with p | p
    · exact (hj.not_ge (Finset.sum_nonneg fun i _ => p i)).elim
    · exact p
  have read0 (j : J) (hd : d j ≤ 0) (hb : c (B j) ≠ 0) : c (Y j) ≠ 0 := by
    have e := transfer j
    rw [Int.toNat_of_nonpos hd, pow_zero, one_mul] at e
    rw [← e, map_mul] at hb
    exact right_ne_zero_of_mul hb
  have special (ys : ∀ i, c (Y (s i)) = 0)
      (bn : ∀ j, h j < 0 → c (B j) = 0) :
      PowerSeries.order (B t) = 1 ∧ 1 + d t ≤ 1 - H ∧ 1 - H ≤ 0 ∧ c (Y t) ≠ 0 := by
    let a := fun j => c (A j)
    let u := Matrix.vecMul a L
    let v := Matrix.vecMul u W
    have cb (j : J) : c (B j) = Matrix.vecMul v R j := by
      have e : c (B j) = Matrix.vecMul a (g.map c) j := by
        simp [B, Matrix.vecMul, dotProduct, map_sum, a]
      rw [e, hg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    have diag (z : J → k) (M : Matrix J J k) (lo : lower M) (j : J)
        (hj : h j ≠ 0) (hz : ∀ i, h i < h j → z i = 0) :
        Matrix.vecMul z M j = z j * M j j := by
      change ∑ i, z i * M i j = _
      apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      intro i _ ne
      by_cases e : M i j = 0
      · exact mul_eq_zero_of_right _ e
      rcases lo.1 i j e with eq | lt | zz
      · contradiction
      · rw [hz i lt, zero_mul]
      · exact (hj zz.2).elim
    have az (j : J) (hj : h j < 1) : a j = 0 :=
      Classical.byContradiction fun nz => hj.ne ((ha j).mp nz)
    have uz (j : J) (hj : h j < 1) : u j = 0 := by
      change ∑ i, a i * L i j = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases e : L i j = 0
      · rw [e, mul_zero]
      have hi : h i < 1 := by
        rcases hL.1 i j e with eq | lt | zz
        · exact eq.symm ▸ hj
        · exact lt.trans hj
        · omega
      rw [az i hi, zero_mul]
    have un (j : J) (hj : h j = 1) : u j ≠ 0 := by
      have nj : h j ≠ 0 := by omega
      unfold u
      rw [diag a L hL j nj (fun i hi => az i (hi.trans_eq hj))]
      exact mul_ne_zero ((ha j).mpr hj) (hL.2 j nj)
    have vw (j : J) (nj : h j ≠ 0) : v j = u (w j) * W (w j) j := by
      change ∑ i, u i * W i j = _
      apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      intro i _ ne
      rw [not_ne_iff.mp (mt (hW i j nj).mp ne), mul_zero]
    have vn (j : J) (hj : h j < 0) : v j = 0 := by
      by_contra nz
      let T := Finset.univ.filter fun i => v i ≠ 0
      have mem (i : J) (e : v i ≠ 0) : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩
      obtain ⟨q, mq, minq⟩ := Finset.exists_min_image T h ⟨j, mem j nz⟩
      have nq := (minq j (mem j nz)).trans_lt hj
      have e := bn q nq
      rw [cb, diag v R hR q nq.ne (fun i hi => by
        by_contra ni
        exact hi.not_ge (minq i (mem i ni)))] at e
      exact mul_ne_zero (Finset.mem_filter.mp mq).2 (hR.2 q nq.ne) e
    have pos (i : I) : 1 ≤ h (w.symm (s i)) := by
      let j := w.symm (s i)
      have eq : h (w j) = 1 := by simp [j, simple]
      have nj : h j ≠ 0 := mt (hw j).mp (by omega)
      have nz : v j ≠ 0 := by
        rw [vw j nj]
        exact mul_ne_zero (un _ eq) ((hW _ _ nj).mpr rfl)
      have := mt (vn j) nz
      change 1 ≤ h j
      omega
    have bounds (j : J) : h j ≤ h (w.symm j) ∧ 0 ≤ h j ∨
        h (w.symm j) ≤ h j ∧ h j ≤ 0 := by
      rw [hwlin]
      rcases sign j with p | p
      · exact Or.inl ⟨Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (p i) (pos i),
          Finset.sum_nonneg fun i _ => p i⟩
      · refine Or.inr ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_nonpos fun i _ => p i⟩
        simpa using mul_le_mul_of_nonpos_left (pos i) (p i)
    have preserve (j : J) : h (w.symm j) = h j := by
      have le : ∀ i ∈ (Finset.univ : Finset J), |h i| ≤ |h (w.symm i)| := by
        intro i _
        rcases bounds i with p | p
        · rw [abs_of_nonneg p.2, abs_of_nonneg (p.2.trans p.1)]
          exact p.1
        · rw [abs_of_nonpos p.2, abs_of_nonpos (p.1.trans p.2)]
          exact neg_le_neg p.1
      have e := (Finset.sum_eq_sum_iff_of_le le).mp
        (w.symm.sum_comp (fun i => |h i|)).symm j (Finset.mem_univ _)
      rcases bounds j with p | p
      · rwa [abs_of_nonneg p.2, abs_of_nonneg (p.2.trans p.1), eq_comm] at e
      · rwa [abs_of_nonpos p.2, abs_of_nonpos (p.1.trans p.2), neg_inj, eq_comm] at e
    have wh (j : J) : h (w j) = h j := by simpa using (preserve (w j)).symm
    have vp (j : J) (hj : h j < 1) (nj : h j ≠ 0) : v j = 0 := by
      rw [vw j nj, uz _ (by rwa [wh]), zero_mul]
    have vz (j : J) (hj : h j < 1) : v j = 0 := by
      by_cases z : h j = 0
      · change ∑ i, u i * W i j = 0
        apply Finset.sum_eq_zero
        intro i _
        by_cases e : W i j = 0
        · rw [e, mul_zero]
        rw [uz i (by rw [hW0 i j z e]; decide), zero_mul]
      · exact vp j hj z
    have np (i : I) : 1 ≤ ν i := by
      have sj := simple i
      have nj : h (s i) ≠ 0 := by omega
      have nz : c (B (s i)) ≠ 0 := by
        rw [cb, diag v R hR _ nj (fun j hj => vz j (hj.trans_eq sj)), vw _ nj]
        exact mul_ne_zero (mul_ne_zero (un _ ((wh _).trans sj)) ((hW _ _ nj).mpr rfl))
          (hR.2 _ nj)
      have di : d (s i) = ν i := by simp [d, hs, Pi.single_apply]
      by_contra e
      exact read0 _ (by rw [di]; omega) nz (ys i)
    have dt : d t ≤ h t := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonpos_left (np i) (nonpos t ht i)
    have wt : w t = t := by
      by_contra ne
      exact (least _ ne).ne (wh t).symm
    have col (z : J → k) : Matrix.vecMul z (g.map c) t =
        z t * L t t * W t t * R t t := by
      have low (i : J) (hi : h i < h t) : z i = 0 := by
        have ne : i ≠ t := fun e => hi.ne (congrArg h e)
        exact (least i ne).asymm hi |>.elim
      rw [hg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
        diag _ R hR t ht.ne (fun i hi => by
          exfalso
          exact (least i (fun e => hi.ne (congrArg h e))).asymm hi)]
      have mid : Matrix.vecMul (Matrix.vecMul z L) W t = Matrix.vecMul z L t * W t t := by
        change ∑ i, Matrix.vecMul z L i * W i t = _
        apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
        intro i _ ne
        have e : W i t = 0 := by
          by_contra nz
          exact ne (((hW _ _ ht.ne).mp nz).trans wt)
        rw [e, mul_zero]
      rw [mid, diag z L hL t ht.ne low]
    have ad : Matrix.vecMul a D t = 0 := by
      change ∑ i, a i * D i t = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases e : a i = 0
      · rw [e, zero_mul]
      have hi := (ha i).mp e
      rw [hD i t (by unfold H; omega), mul_zero]
    let a1 := fun j => PowerSeries.coeff 1 (A j)
    have first : PowerSeries.coeff 1 (B t) ≠ 0 := by
      have e : PowerSeries.coeff 1 (B t) =
          Matrix.vecMul a1 (g.map c) t + Matrix.vecMul a (g.map (PowerSeries.coeff 1)) t := by
        change PowerSeries.coeff 1 (∑ i, A i * g i t) =
          (∑ i, a1 i * c (g i t)) + ∑ i, a i * PowerSeries.coeff 1 (g i t)
        rw [map_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact (PowerSeries.coeff_one_mul (A i) (g i t)).trans
          (congrArg (_ + ·) (mul_comm _ _))
      rw [e, hg1, ← Matrix.vecMul_vecMul, col, col, ad, zero_mul, zero_mul, zero_mul, add_zero]
      have at1 : a1 t ≠ 0 := (PowerSeries.order_eq_nat (n := 1) |>.mp (by simpa using hat)).1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero at1 (hL.2 t ht.ne))
        ((hW t t ht.ne).mpr wt.symm)) (hR.2 t ht.ne)
    have ord : PowerSeries.order (B t) = 1 := by
      rw [← Nat.cast_one (R := ℕ∞), PowerSeries.order_eq_nat]
      refine ⟨first, ?_⟩
      intro i hi
      have : i = 0 := by omega
      rw [this, PowerSeries.coeff_zero_eq_constantCoeff]
      exact bn t ht
    refine ⟨ord, by unfold H; omega, by omega, ?_⟩
    have e := transfer t
    rw [Int.toNat_of_nonpos (dt.trans ht.le), pow_zero, one_mul] at e
    rw [← e] at first
    unfold X at first
    rw [PowerSeries.coeff_X_pow_mul'] at first
    split at first
    · rw [show 1 - (-d t).toNat = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff] at first
      exact first
    · contradiction
  have root : ∃ j, h j ≠ 0 ∧ c (Y j) ≠ 0 := by
    by_contra! none
    have bn (j : J) (hj : h j < 0) : c (B j) = 0 := by
      by_contra nz
      have hd : d j ≤ 0 := Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (nonpos j hj i) (hn i)
      exact read0 j hd nz (none j hj.ne)
    exact (special (fun i => none _ (by rw [simple]; decide)) bn).2.2.2 (none t ht.ne)
  have fn : f ≠ 0 := by
    intro e
    obtain ⟨j, _, nz⟩ := root
    apply nz
    have z (i : U) : c (F i) = 0 := congrFun e i
    simp [Y, Matrix.vecMul, dotProduct, map_sum, z]
  refine ⟨root, special, fn, ?_⟩
  intro P S b unit annih onto
  by_contra! van
  have z : Matrix.vecMul f P = 0 := by
    funext j
    by_cases mem : j ∈ S
    · exact van j mem
    obtain ⟨x, xb, ex⟩ := onto (Pi.single j 1)
    have e := annih x xb
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at e
    · simpa [ex j mem] using e
    · intro i _ ne
      by_cases mi : i ∈ S
      · rw [van i mi, zero_mul]
      · rw [ex i mi, Pi.single_eq_of_ne ne, mul_zero]
  obtain ⟨Q, rfl⟩ := unit
  apply fn
  have e := congrArg (fun z : U → k => Matrix.vecMul z (↑Q⁻¹ : Matrix U U k)) z
  simpa [Matrix.vecMul_vecMul] using e
