import Mathlib

set_option maxHeartbeats 6300000 in
theorem Conjectures.LanglandsBridges.NegativeFlagProjectiveRecoveryBounds : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (g A : ℕ), 1 < g →
      let N := 81 * (g - 1)
      let V := fun n : ℕ => Fin n → k
      ∃ c : ℕ, 0 < c ∧
        ∀ (p r : ℕ) (H P L D : ℤ → ℕ), (N ≤ p + r →
          (∃ R : ℤ, ∀ i : ℤ, (R < |i| → P i = 0)) →
          (∀ i : ℤ, D i ≤ ∑ J : Finset (Fin r),
            if p + J.card < N ∧ |i - ((r : ℤ) - (J.card : ℤ))| ≤ (A : ℤ)
            then A else 0) →
          ∀ (δ : ∀ i, (V (H i) × V (H (i + 1))) →ₗ[k] V (L i))
            (ρ : ∀ i, V (L i) →ₗ[k] V (P i))
            (η : ∀ i, V (P (i + 1)) →ₗ[k] V (L i))
            (γ : ∀ i, V (P i) →ₗ[k] V (P (i + 2))),
            let rk := fun {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
              [Module k X] [Module k Y] (u : X →ₗ[k] Y) =>
              Module.finrank k ↥(LinearMap.range u)
            let f := fun i : ℤ => (ρ i).comp ((δ i).comp
              (LinearMap.inl k (V (H i)) (V (H (i + 1)))))
            let e := fun i : ℤ => P i - rk (f i) +
              Module.finrank k ↥(LinearMap.ker (f (i + 1)))
            (∀ i : ℤ, Module.finrank k ↥(LinearMap.ker (δ i)) ≤ D (i + 1) ∧
              L i ≤ rk (δ i) + D (i + 2)) →
            (∀ i : ℤ, LinearMap.range (ρ i) = LinearMap.ker (γ i) ∧
              LinearMap.range (η i) = LinearMap.ker (ρ i) ∧
              rk (η i) + rk (γ (i - 1)) = P (i + 1)) →
            (∀ i : ℤ, ∀ v : V (H (i + 1)), δ i (0,v) = η i (f (i + 1) v)) →
            (∀ i, (γ i).comp (f i) = 0) ∧
            (∀ i : ℤ, ((c : ℤ) < |i - (r : ℤ)| → D i = 0 ∧ e i = 0)) ∧
            (∀ S : Finset ℤ, (∑ i ∈ S, D i) ≤ c * (1 + p + r) ^ (N - 1) ∧
              (∑ i ∈ S, e i) ≤ c * (1 + p + r) ^ (N - 1)) ∧
            (N ≤ p → ∀ i, D i = 0 ∧ Function.Bijective (f i)) ∧
            (p = 0 → ∀ B : ℕ, (B + c + 1 < r →
              (∀ i : ℤ, (|i| ≤ (B : ℤ) → Function.Bijective (f i))) ∧
              ∀ T : ℤ → ℕ,
                ((∀ i, H i = 133 ^ r * T i) →
                  (∑ i ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), P i) =
                    133 ^ r * ∑ i ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), T i))))) := by
  classical
  intro k _ _ g A hg N V
  let W := N + A + 5
  let c := W + (2 * W + 1) * (4 * (W+1) + 4) * (A * N)
  have wc : W ≤ c := Nat.le_add_right _ _
  have ww : W = N + A + 5 := rfl
  refine ⟨c, by omega, ?_⟩
  intro p r H P L D hnr hP hD δ ρ η γ rk f e hδ hρ link
  obtain ⟨R,hR⟩ := hP
  let Y (i : ℤ) := P i - rk (f i)
  let G (i : ℤ) := rk (γ i)
  let Z (i : ℤ) := Module.finrank k ↥(LinearMap.ker (f i))
  have kdim (i : ℤ) : rk (f i) + Z i = H i := by
    simpa [V] using (f i).finrank_range_add_finrank_ker
  have incl (i : ℤ) : LinearMap.range (f i) ≤ LinearMap.ker (γ i) := by
    rw [← (hρ i).1]
    exact LinearMap.range_comp_le_range _ _
  have gd (i : ℤ) : G i + rk (ρ i) = P i := by
    have h := (γ i).finrank_range_add_finrank_ker
    rw [← (hρ i).1] at h
    simpa [V] using h
  have ry (i : ℤ) : G i ≤ Y i ∧ Y i + rk (f i) = P i := by
    have hh : rk (f i) ≤ rk (ρ i) := by
      have inc := incl i
      rw [← (hρ i).1] at inc
      exact Submodule.finrank_mono inc
    have := gd i
    dsimp only [Y]
    omega
  have sec (i : ℤ) : Z (i+1) ≤ D (i+1) ∧ H (i+1) ≤ rk (η i) + D (i+1) := by
    let u := (η i).comp (f (i+1))
    let inj := LinearMap.inr k (V (H i)) (V (H (i+1)))
    let a : LinearMap.ker u →ₗ[k] LinearMap.ker (δ i) :=
      (inj.comp (LinearMap.ker u).subtype).codRestrict _ (by
        intro x
        change δ i (0, x.val) = 0
        rw [link]
        exact x.property)
    have hi : Function.Injective a := by
      intro x y he
      exact Subtype.ext (LinearMap.inr_injective (R := k) (M := V (H i))
        (congrArg Subtype.val he))
    have ku := (LinearMap.finrank_le_finrank_of_injective hi).trans (hδ i).1
    have hu : rk u + Module.finrank k ↥(LinearMap.ker u) = H (i+1) := by
      simpa [V] using u.finrank_range_add_finrank_ker
    have hr : rk u ≤ rk (η i) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    exact ⟨(Submodule.finrank_mono (LinearMap.ker_le_ker_comp (f (i+1)) (η i))).trans ku,
      hu.ge.trans (Nat.add_le_add hr ku)⟩
  have zd (i : ℤ) : Z i ≤ D i := by simpa using (sec (i-1)).1
  have upper (i : ℤ) : Y i ≤ G i + D i + D (i+1) + D (i+2) ∧
      G (i+1) ≤ G (i-1) + D i + D (i+1) + D (i+2) := by
    have he : rk (ρ i) + rk (η i) = L i := by
      have h := (ρ i).finrank_range_add_finrank_ker
      rw [← (hρ i).2.1] at h
      simpa [V] using h
    have hl : rk (δ i) ≤ H i + H (i+1) := by
      simpa [V,Module.finrank_prod] using (δ i).finrank_range_le
    have h1 : rk (η i) + G (i-1) = P (i+1) := (hρ i).2.2
    have h2 := (hδ i).2
    have h3 := (sec i).2
    have h4 := kdim i
    have h5 := kdim (i+1)
    have h6 := ry i
    have h7 := ry (i+1)
    have h8 := gd i
    have h9 := zd i
    have h10 := zd (i+1)
    omega
  have lower (i : ℤ) : G i ≤ G (i+2) + 2 * D (i+2) + D (i+3) + D (i+4) := by
    have dh (l : ℤ) : G (l-1) ≤ Y (l+1) + D (l+1) := by
      have h1 : rk (η l) + G (l-1) = P (l+1) := (hρ l).2.2
      have h2 := (sec l).2
      have h3 := kdim (l+1)
      have h4 := ry (l+1)
      omega
    have hu := dh (i+1)
    rw [add_sub_cancel_right, show i+1+1=i+2 by ring] at hu
    have h4 := (upper (i+2)).1
    rw [show i+2+1=i+3 by ring, show i+2+2=i+4 by ring] at h4
    omega
  let M := (1+p+r) ^ (N-1)
  let Q := if N ≤ p then 0 else A*N*M
  have dz (i : ℤ) (hi : (N : ℤ) + A < |i - r|) : D i = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (hD i).trans
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro J _
    split
    next hh =>
      have hl := abs_le.mp hh.2
      rw [lt_abs] at hi
      omega
    · rfl
  have db (i : ℤ) : D i ≤ Q := by
    apply (hD i).trans
    dsimp only [Q]
    split
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (by omega)]
    · rw [← Finset.powerset_univ, Finset.sum_powerset]
      calc
        _ ≤ ∑ j ∈ Finset.range ((Finset.univ : Finset (Fin r)).card+1),
            if j < N then M * A else 0 := by
          apply Finset.sum_le_sum
          intro j _
          split
          next hj =>
            calc
              _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin r)).powersetCard j, A := by
                exact Finset.sum_le_sum (fun _ _ => by split <;> omega)
              _ ≤ M * A := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                  Finset.card_univ, Fintype.card_fin]
                apply Nat.mul_le_mul_right
                refine (Nat.choose_le_pow _ _).trans ?_
                exact (Nat.pow_le_pow_left (by omega : r ≤ 1+p+r) j).trans
                  (Nat.pow_le_pow_right (by omega : 0 < 1+p+r) (by omega : j ≤ N-1))
          next hj =>
            apply le_of_eq
            apply Finset.sum_eq_zero
            intro J hJ
            have := (Finset.mem_powersetCard.mp hJ).2
            rw [if_neg (by omega)]
        _ ≤ ∑ _j ∈ Finset.range N, M * A := by
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        _ = A*N*M := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]; ring
  have gz (i : ℤ) (hi : R < |i|) : G i = 0 := by
    have h := gd i
    have hz := hR i hi
    omega
  have far (i : ℤ) (hi : (W : ℤ) < |i - r|) : G i = 0 := by
    rcases lt_abs.mp hi with h | h
    · have grow (m : ℕ) : G i ≤ G (i + 2 * (m : ℤ)) := by
        induction m with
        | zero => simp
        | succ m ih =>
          have u := lower (i+2*(m:ℤ))
          rw [dz _ (by rw [lt_abs]; omega), dz _ (by rw [lt_abs]; omega), dz _ (by rw [lt_abs]; omega)] at u
          rw [show i+2*((m+1:ℕ):ℤ) = i+2*(m:ℤ)+2 by push_cast; ring]
          omega
      have ge := grow (R.natAbs+i.natAbs+1)
      rw [gz (i + 2*((R.natAbs+i.natAbs+1:ℕ):ℤ)) (by rw [lt_abs]; omega)] at ge
      exact Nat.eq_zero_of_le_zero ge
    · have grow (m : ℕ) : G i ≤ G (i - 2 * (m : ℤ)) := by
        induction m with
        | zero => simp
        | succ m ih =>
          let j := i-2*(m:ℤ)-1
          have u := (upper j).2
          rw [dz _ (by dsimp [j]; rw [lt_abs]; omega), dz _ (by dsimp [j]; rw [lt_abs]; omega),
            dz _ (by dsimp [j]; rw [lt_abs]; omega)] at u
          rw [show j+1=i-2*(m:ℤ) by dsimp [j];ring] at u
          rw [show i-2*((m+1:ℕ):ℤ) = j-1 by dsimp [j];push_cast;ring]
          omega
      have ge := grow (R.natAbs+i.natAbs+1)
      rw [gz (i - 2*((R.natAbs+i.natAbs+1:ℕ):ℤ)) (by rw [lt_abs]; omega)] at ge
      exact Nat.eq_zero_of_le_zero ge
  have eb (i : ℤ) : e i ≤ G i + D i + 2 * D (i+1) + D (i+2) := by
    change Y i + Z (i+1) ≤ _
    have zz := zd (i+1)
    have := (upper i).1
    omega
  have tail (i : ℤ) (h : (W : ℤ) < |i-r|) : D i = 0 ∧ e i = 0 := by
    have h1 := eb i
    have hh := lt_abs.mp h
    have h2 := dz i (by omega)
    rw [far i h, h2, dz _ (by rw [lt_abs]; omega), dz _ (by rw [lt_abs]; omega)] at h1
    exact ⟨h2, by omega⟩
  have bounds (i : ℤ) : e i ≤ (4 * (W+1) + 4) * Q := by
    have walk (m : ℕ) : G i ≤ G (i + 2 * (m : ℤ)) + 4*m*Q := by
      induction m with
      | zero => simp
      | succ m ih =>
        let j := i+2*(m:ℤ)
        have hl := lower j
        have h2 := db (j+2)
        have h3 := db (j+3)
        have h4 := db (j+4)
        rw [show i + 2 * ((m+1:ℕ):ℤ) = j + 2 by dsimp [j]; push_cast; ring,
          show 4*(m+1)*Q=4*m*Q+4*Q by ring]
        change G i ≤ G j + 4*m*Q at ih
        omega
    by_cases h : (W : ℤ) < |i-r|
    · rw [(tail i h).2]
      exact Nat.zero_le _
    have hl := walk (W+1)
    have hab := abs_le.mp (le_of_not_gt h)
    rw [far (i+2*((W+1:ℕ):ℤ)) (by rw [lt_abs]; omega)] at hl
    have b0 := db i
    have b1 := db (i+1)
    have b2 := db (i+2)
    have ee := eb i
    rw [Nat.add_mul]
    omega
  have sum (d : ℤ → ℕ) (small : ∀ i, d i ≤ (4*(W+1)+4) * Q)
      (out : ∀ i : ℤ, (W : ℤ) < |i-r| → d i = 0)
      (S : Finset ℤ) : (∑ i ∈ S, d i) ≤ c * M := by
    let I := Finset.Icc ((r : ℤ) - W) ((r : ℤ) + W)
    have hi : I.card = 2*W+1 := by
      dsimp only [I]
      rw [Int.card_Icc]
      omega
    have hq : Q ≤ A*N*M := by dsimp only [Q]; split <;> omega
    calc
      _ = ∑ i ∈ S.filter (fun i => i ∈ I), d i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ I
        · simp only [if_pos h]
        · rw [if_neg h]
          apply out
          simp only [I, Finset.mem_Icc] at h
          rw [lt_abs]
          omega
      _ ≤ ∑ i ∈ I, d i := Finset.sum_le_sum_of_subset
        (fun _ h => (Finset.mem_filter.mp h).2)
      _ ≤ ∑ _i ∈ I, (4*(W+1)+4) * (A*N*M) := Finset.sum_le_sum
        (fun i _ => (small i).trans (Nat.mul_le_mul_left _ hq))
      _ = (2*W+1) * (4*(W+1)+4) * (A*N) * M := by
        rw [Finset.sum_const,smul_eq_mul,hi]
        ring
      _ ≤ c * M := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have good (i : ℤ) (ed : e i = 0) (di : D i = 0) :
      Function.Bijective (f i) ∧ H i = P i := by
    change Y i + Z (i+1) = 0 at ed
    have hy := (ry i).2
    have hk := kdim i
    have he := zd i
    have hz : Z i = 0 := by omega
    have hh : rk (f i) = P i := by omega
    refine ⟨⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz),
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩, by omega⟩
    simpa [V] using hh
  refine ⟨?_, fun i h => tail i (by omega), ?_, ?_, ?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (incl i (show f i x ∈ LinearMap.range (f i) from ⟨x,rfl⟩))
  · intro S
    refine ⟨sum D (fun i => (db i).trans ?_) (fun i h => (tail i h).1) S,
      sum e bounds (fun i h => (tail i h).2) S⟩
    exact Nat.le_mul_of_pos_left _ (by omega)
  · intro h i
    have hq : Q = 0 := if_pos h
    have hd := db i
    have he := bounds i
    rw [hq, mul_zero] at he
    have hdi : D i = 0 := by omega
    exact ⟨hdi,(good i (Nat.eq_zero_of_le_zero he) hdi).1⟩
  · intro _ B hb
    have gr (i : ℤ) (hi : |i| ≤ (B : ℤ)) := good i
      (tail i (by rw [lt_abs]; rw [abs_le] at hi; omega)).2 (tail i (by rw [lt_abs]; rw [abs_le] at hi; omega)).1
    refine ⟨fun i hi => (gr i hi).1,?_⟩
    intro T ht
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact (gr i (by rw [abs_le]; omega)).2.symm.trans (ht i)
