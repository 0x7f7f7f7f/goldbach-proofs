import Mathlib

namespace Conjectures.Liuxiv.OperCompanionGaugeAux

private noncomputable def buildP {R : Type} [CommRing R] (D : R →+ R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : ℕ → ℕ → R
  | 0, i => if i = 0 then 1 else 0
  | j + 1, i =>
    if h : j + 1 < n then
      if i = j + 1 then 1
      else if i ≤ j then
        (if i = 0 then 0 else buildP D A j (i - 1)) +
        D (buildP D A j i) -
        ∑ k : Fin (j + 1), buildP D A k.val i * A ⟨k.val, by omega⟩ ⟨j, by omega⟩
      else 0
    else 0
termination_by j => j
decreasing_by
  all_goals omega

private lemma buildP_self {R : Type} [CommRing R] (D : R →+ R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    buildP D A i.val i.val = 1 := by
  cases h : i.val with
  | zero => simp [buildP]
  | succ j =>
    unfold buildP
    have hj : j + 1 < n := by omega
    simp [hj]

private lemma buildP_gt {R : Type} [CommRing R] (D : R →+ R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : ℕ) (h : j < i) :
    buildP D A j i = 0 := by
  cases j with
  | zero =>
    have hi : i ≠ 0 := by omega
    simp [buildP, hi]
  | succ j =>
    unfold buildP
    by_cases h1 : j + 1 < n
    · have h2 : i ≠ j + 1 := by omega
      have h3 : ¬ i ≤ j := by omega
      simp [h1, h2, h3]
    · simp [h1]

private lemma BP_apply {R : Type} [CommRing R] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) R) (c : Fin n → R)
    (hdiag : ∀ i, P i i = 1) (hlow : ∀ i j, j < i → P i j = 0)
    (i j : Fin n) :
    ((Matrix.of fun a b : Fin n =>
        if b.val + 1 = n then c a else if a.val = b.val + 1 then 1 else 0) * P) i j =
      (if h : 0 < i.val then P ⟨i.val - 1, by omega⟩ j else 0) +
      (if j.val + 1 = n then c i else 0) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlast : P ⟨n - 1, by omega⟩ j = if j.val + 1 = n then 1 else 0 := by
    by_cases hj : j.val + 1 = n
    · have : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp [hj, this, hdiag]
    · have : j < ⟨n - 1, by omega⟩ := by
        show j.val < n - 1
        omega
      simp [hj, hlow _ _ this]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    let k1 : Fin n := ⟨i.val - 1, by omega⟩
    let k2 : Fin n := ⟨n - 1, by omega⟩
    have hne : k1 ≠ k2 := by
      intro heq
      have := congr_arg Fin.val heq
      dsimp [k1, k2] at this
      omega
    have hsum :
        ∑ k : Fin n, (if k.val + 1 = n then c i else if i.val = k.val + 1 then 1 else 0) * P k j =
          (if k1.val + 1 = n then c i else if i.val = k1.val + 1 then 1 else 0) * P k1 j +
          (if k2.val + 1 = n then c i else if i.val = k2.val + 1 then 1 else 0) * P k2 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k1)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k2⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase k1).erase k2,
          (if k.val + 1 = n then c i else if i.val = k.val + 1 then 1 else 0) * P k j = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk2 : k ≠ k2 := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ k1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have h1 : k.val + 1 ≠ n := by
          intro h
          apply hk2
          exact Fin.ext (by dsimp [k2]; omega)
        have h2 : i.val ≠ k.val + 1 := by
          intro h
          apply hk1
          exact Fin.ext (by dsimp [k1]; omega)
        simp [h1, h2]
      rw [hzero, add_zero]
    rw [hsum]
    have h1n : k1.val + 1 ≠ n := by dsimp [k1]; omega
    have h1i : i.val = k1.val + 1 := by dsimp [k1]; omega
    have h2n : k2.val + 1 = n := by dsimp [k2]; omega
    simp only [h1n, ↓reduceIte, h1i, one_mul, h2n]
    rw [hlast]
    split_ifs <;> simp [k1]
  · rw [dif_neg hi, zero_add]
    let k2 : Fin n := ⟨n - 1, by omega⟩
    rw [Finset.sum_eq_single k2]
    · have h2n : k2.val + 1 = n := by dsimp [k2]; omega
      simp only [h2n, ↓reduceIte]
      rw [hlast]
      split_ifs <;> simp
    · intro k _ hk
      have h1 : k.val + 1 ≠ n := by
        intro h
        apply hk
        exact Fin.ext (by dsimp [k2]; omega)
      have h2 : i.val ≠ k.val + 1 := by omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k2) h

private lemma PA_split {R : Type} [CommRing R] {n : ℕ}
    (P A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j < i → A i j = if i.val = j.val + 1 then 1 else 0)
    (i j : Fin n) :
    (P * A) i j =
      (∑ k : Fin n, if k.val ≤ j.val then P i k * A k j else 0) +
      (if hj : j.val + 1 < n then P i ⟨j.val + 1, hj⟩ else 0) := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val + 1 < n
  · rw [dif_pos hj]
    let kj : Fin n := ⟨j.val + 1, hj⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kj)]
    have hkj : A kj j = 1 := by
      have hlt : j < kj := by show j.val < j.val + 1; omega
      rw [hA kj j hlt]
      simp [kj]
    have hsum1 :
        ∑ k ∈ Finset.univ.erase kj, P i k * A k j =
          ∑ k : Fin n, if k.val ≤ j.val then P i k * A k j else 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => if k.val ≤ j.val then P i k * A k j else 0) (Finset.mem_univ kj)]
      have hkj_not : ¬ kj.val ≤ j.val := by dsimp [kj]; omega
      rw [if_neg hkj_not, zero_add]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hle : k.val ≤ j.val
      · simp [hle]
      · rw [if_neg hle]
        have hlt : j < k := by show j.val < k.val; omega
        have hne : k.val ≠ j.val + 1 := by
          intro h
          have : k = kj := Fin.ext h
          exact (Finset.mem_erase.mp hk).1 this
        rw [hA k j hlt, if_neg hne, mul_zero]
    rw [hkj, mul_one, hsum1, add_comm]
  · rw [dif_neg hj, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hle : k.val ≤ j.val := by omega
    simp [hle]

private lemma sum_fin_eq_sum_le {R : Type} [CommRing R] {n : ℕ}
    (j : ℕ) (hj : j < n) (f : ℕ → R) :
    ∑ k : Fin (j + 1), f k.val =
      ∑ k : Fin n, if k.val ≤ j then f k.val else 0 := by
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk => ⟨k.val, by
    have := (Finset.mem_filter.mp hk).2
    omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro b _
    refine ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
  · intro _ _; rfl

end Conjectures.Liuxiv.OperCompanionGaugeAux

theorem Conjectures.Liuxiv.OperCompanionGauge : (∀ (R : Type) [CommRing R] (D : R →+ R),
  (∀ x y, D (x * y) = D x * y + x * D y) →
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
  (∀ i j, j < i → A i j = if i.val = j.val + 1 then 1 else 0) →
  ∃! p : Matrix (Fin n) (Fin n) R × (Fin n → R),
    let B := Matrix.of fun i j : Fin n =>
      if j.val + 1 = n then p.2 i else if i.val = j.val + 1 then 1 else 0
    (∀ i, p.1 i i = 1) ∧ (∀ i j, j < i → p.1 i j = 0) ∧
      p.1 * A = B * p.1 + p.1.map D) := by
  intro R _ D _ n A hA
  open Conjectures.Liuxiv.OperCompanionGaugeAux in
  let P0 : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => buildP D A j.val i.val
  have hP0_diag : ∀ i, P0 i i = 1 := fun i => buildP_self D A i
  have hP0_low : ∀ i j, j < i → P0 i j = 0 := fun i j h => buildP_gt D A i.val j.val h
  let c0 : Fin n → R := fun i =>
    if hn : 0 < n then
      let last : Fin n := ⟨n - 1, by omega⟩
      (P0 * A) i last - (if h : 0 < i.val then P0 ⟨i.val - 1, by omega⟩ last else 0) - D (P0 i last)
    else 0
  refine ⟨(P0, c0), ?_, ?_⟩
  · refine ⟨hP0_diag, hP0_low, ?_⟩
    dsimp only
    ext i j
    rw [Matrix.add_apply, Matrix.map_apply]
    rw [BP_apply P0 c0 hP0_diag hP0_low i j]
    by_cases hj : j.val + 1 = n
    · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hjlast : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [c0, dif_pos hn, hj, ↓reduceIte]
      rw [hjlast]
      ring
    · rw [if_neg hj, add_zero]
      have hjn : j.val + 1 < n := by omega
      rw [PA_split P0 A hA i j, dif_pos hjn]
      by_cases hle : i.val ≤ j.val
      · have hval : P0 i ⟨j.val + 1, hjn⟩ =
            (if i.val = 0 then 0 else buildP D A j.val (i.val - 1)) +
            D (buildP D A j.val i.val) -
            ∑ k : Fin (j.val + 1), buildP D A k.val i.val * A ⟨k.val, by omega⟩ ⟨j.val, by omega⟩ := by
          dsimp [P0]
          conv_lhs => unfold buildP
          have hne : i.val ≠ j.val + 1 := by omega
          simp [hjn, hne, hle]
        have hsum_eq :
            ∑ k : Fin (j.val + 1), buildP D A k.val i.val * A ⟨k.val, by omega⟩ ⟨j.val, by omega⟩ =
              ∑ k : Fin n, if k.val ≤ j.val then P0 i k * A k j else 0 := by
          let f : ℕ → R := fun m =>
            if hm : m < n then buildP D A m i.val * A ⟨m, hm⟩ j else 0
          have h1 : ∑ k : Fin (j.val + 1), buildP D A k.val i.val * A ⟨k.val, by omega⟩ ⟨j.val, by omega⟩ =
              ∑ k : Fin (j.val + 1), f k.val := by
            apply Finset.sum_congr rfl
            intro k _
            have hk : k.val < n := by omega
            simp [f, hk]
          rw [h1, sum_fin_eq_sum_le j.val j.isLt f]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k.val ≤ j.val <;> simp [hk, f, k.isLt, P0]
        rw [hsum_eq] at hval
        rw [hval]
        by_cases hi0 : 0 < i.val
        · have hine : i.val ≠ 0 := by omega
          simp only [dif_pos hi0, if_neg hine, P0, Matrix.of_apply]
          ring
        · have hieq : i.val = 0 := by omega
          simp only [dif_neg hi0, if_pos hieq, P0, Matrix.of_apply]
          ring
      · have hgt : j.val < i.val := by omega
        have hPij : P0 i j = 0 := hP0_low i j hgt
        have hsum0 : ∑ k : Fin n, (if k.val ≤ j.val then P0 i k * A k j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          split_ifs with hk
          · have hlt : k < i := by show k.val < i.val; omega
            rw [hP0_low i k hlt, zero_mul]
          · rfl
        rw [hsum0, zero_add, hPij, map_zero, add_zero]
        by_cases heq : i.val = j.val + 1
        · have hi0 : 0 < i.val := by omega
          rw [dif_pos hi0]
          have h1 : (⟨j.val + 1, hjn⟩ : Fin n) = i := Fin.ext heq.symm
          have h2 : (⟨i.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [h1, h2, hP0_diag, hP0_diag]
        · have hgt1 : j.val + 1 < i.val := by omega
          have hi0 : 0 < i.val := by omega
          rw [dif_pos hi0]
          have h1 : (⟨j.val + 1, hjn⟩ : Fin n) < i := by show j.val + 1 < i.val; omega
          have h2 : j < (⟨i.val - 1, by omega⟩ : Fin n) := by show j.val < i.val - 1; omega
          rw [hP0_low _ _ h1, hP0_low _ _ h2]
  · rintro ⟨P, c⟩ ⟨hdiag, hlow, heq⟩
    dsimp only at hdiag hlow heq
    have hP_eq : P = P0 := by
      have hcol : ∀ (j : ℕ) (hj : j < n) (i : Fin n), P i ⟨j, hj⟩ = P0 i ⟨j, hj⟩ := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hj i
          by_cases hgt : j < i.val
          · rw [hlow i ⟨j, hj⟩ (by show j < i.val; omega),
                hP0_low i ⟨j, hj⟩ (by show j < i.val; omega)]
          · by_cases heqj : j = i.val
            · have : (⟨j, hj⟩ : Fin n) = i := Fin.ext heqj
              rw [this, hdiag i, hP0_diag i]
            · cases j with
              | zero => omega
              | succ j' =>
                have hj'n : j' < n := by omega
                have hne_n : j' + 1 ≠ n := by omega
                have hEntry := congr_fun (congr_fun heq i) ⟨j', hj'n⟩
                rw [Matrix.add_apply, Matrix.map_apply, BP_apply P c hdiag hlow i ⟨j', hj'n⟩,
                    PA_split P A hA i ⟨j', hj'n⟩, dif_pos hj, if_neg hne_n, add_zero] at hEntry
                have hEntry0 :
                    (∑ k : Fin n, if k.val ≤ j' then P0 i k * A k ⟨j', hj'n⟩ else 0) +
                      P0 i ⟨j' + 1, hj⟩ =
                    (if h : 0 < i.val then P0 ⟨i.val - 1, by omega⟩ ⟨j', hj'n⟩ else 0) +
                      D (P0 i ⟨j', hj'n⟩) := by
                  have hP0_col : P0 i ⟨j' + 1, hj⟩ =
                      (if i.val = 0 then 0 else buildP D A j' (i.val - 1)) +
                      D (buildP D A j' i.val) -
                      ∑ k : Fin (j' + 1), buildP D A k.val i.val * A ⟨k.val, by omega⟩ ⟨j', hj'n⟩ := by
                    dsimp [P0]
                    conv_lhs => unfold buildP
                    have hne : i.val ≠ j' + 1 := by omega
                    have hle : i.val ≤ j' := by omega
                    simp [hj, hne, hle]
                  have hsum_eq :
                      ∑ k : Fin (j' + 1), buildP D A k.val i.val * A ⟨k.val, by omega⟩ ⟨j', hj'n⟩ =
                        ∑ k : Fin n, if k.val ≤ j' then P0 i k * A k ⟨j', hj'n⟩ else 0 := by
                    let f : ℕ → R := fun m =>
                      if hm : m < n then buildP D A m i.val * A ⟨m, hm⟩ ⟨j', hj'n⟩ else 0
                    have h1 : ∑ k : Fin (j' + 1), buildP D A k.val i.val * A ⟨k.val, by omega⟩ ⟨j', hj'n⟩ =
                        ∑ k : Fin (j' + 1), f k.val := by
                      apply Finset.sum_congr rfl
                      intro k _
                      have hk : k.val < n := by omega
                      simp [f, hk]
                    rw [h1, sum_fin_eq_sum_le j' hj'n f]
                    apply Finset.sum_congr rfl
                    intro k _
                    by_cases hk : k.val ≤ j' <;> simp [hk, f, k.isLt, P0]
                  rw [hsum_eq] at hP0_col
                  rw [hP0_col]
                  by_cases hi0 : 0 < i.val
                  · have hine : i.val ≠ 0 := by omega
                    simp only [dif_pos hi0, if_neg hine, P0, Matrix.of_apply]
                    ring
                  · have hieq : i.val = 0 := by omega
                    simp only [dif_neg hi0, if_pos hieq, P0, Matrix.of_apply]
                    ring
                have hsum_same :
                    (∑ k : Fin n, if k.val ≤ j' then P i k * A k ⟨j', hj'n⟩ else 0) =
                    (∑ k : Fin n, if k.val ≤ j' then P0 i k * A k ⟨j', hj'n⟩ else 0) := by
                  apply Finset.sum_congr rfl
                  intro k _
                  by_cases hk : k.val ≤ j'
                  · simp only [if_pos hk]
                    rw [ih k.val (by omega) k.isLt i]
                  · simp [hk]
                have hprev_same :
                    (if h : 0 < i.val then P ⟨i.val - 1, by omega⟩ ⟨j', hj'n⟩ else 0) =
                    (if h : 0 < i.val then P0 ⟨i.val - 1, by omega⟩ ⟨j', hj'n⟩ else 0) := by
                  split_ifs with hi0
                  · exact ih j' (by omega) hj'n ⟨i.val - 1, by omega⟩
                  · rfl
                have hdiag_same : P i ⟨j', hj'n⟩ = P0 i ⟨j', hj'n⟩ := ih j' (by omega) hj'n i
                rw [hsum_same, hprev_same, hdiag_same] at hEntry
                linear_combination hEntry - hEntry0
      ext i j
      exact hcol j.val j.isLt i
    subst hP_eq
    have hc_eq : c = c0 := by
      funext i
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      let last : Fin n := ⟨n - 1, by omega⟩
      have hEntry := congr_fun (congr_fun heq i) last
      rw [Matrix.add_apply, Matrix.map_apply, BP_apply P0 c hP0_diag hP0_low i last] at hEntry
      have hlast : last.val + 1 = n := by dsimp [last]; omega
      simp only [hlast, ↓reduceIte] at hEntry
      dsimp [c0]
      rw [dif_pos hn]
      linear_combination -hEntry
    exact Prod.ext rfl hc_eq
