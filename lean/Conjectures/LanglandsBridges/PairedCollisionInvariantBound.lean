import Mathlib

open scoped BigOperators

namespace PairedCollisionAux

/-! ### Part A: Polynomial loss bound (pure ℕ combinatorics) -/

private def countVec {r d : ℕ} (w : Fin r → Fin d) (a : Fin d) : ℕ :=
  (Finset.univ.filter (fun s : Fin r => w s = a)).card

private theorem sum_countVec {r d : ℕ} (w : Fin r → Fin d) :
    ∑ a : Fin d, countVec w a = r := by
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin d)))
    (f := w) (fun _ _ => Finset.mem_univ _)
  simpa [countVec] using h1.symm

/-- Number of words `Fin r → Fin d` with prescribed letter counts `k` satisfies
    `card * ∏ a, (k a)! = r!`. -/
private theorem card_words_with_count_mul_prod_fac (r d : ℕ) (k : Fin d → ℕ)
    (hk : ∑ a : Fin d, k a = r) :
    ((Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k)).card) *
        (∏ a : Fin d, Nat.factorial (k a)) =
      Nat.factorial r := by
  let S := Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k)
  -- Pick a canonical word w0 with countVec w0 = k by induction on r?
  -- Even simpler: prove by induction on r!
  induction r generalizing k with
  | zero =>
    have hk0 : ∀ a, k a = 0 := fun a => by
      have hle : k a ≤ ∑ b, k b :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    have hcard : (Finset.univ.filter (fun w : Fin 0 → Fin d => countVec w = k)).card = 1 := by
      have heq : Finset.univ.filter (fun w : Fin 0 → Fin d => countVec w = k) = {Fin.elim0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim _ _
        · rintro rfl
          ext a
          simp [countVec, hk0 a]
      rw [heq, Finset.card_singleton]
    have hprod : ∏ a : Fin d, Nat.factorial (k a) = 1 :=
      Finset.prod_eq_one fun a _ => by rw [hk0 a]; rfl
    rw [hcard, hprod]
    rfl
  | succ r ih =>
    -- Partition by last letter a = w (Fin.last r)
    have hfib :
        (Finset.univ.filter (fun w : Fin (r + 1) → Fin d => countVec w = k)).card =
          ∑ a : Fin d,
            (Finset.univ.filter (fun w : Fin (r + 1) → Fin d =>
              countVec w = k ∧ w (Fin.last r) = a)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun w : Fin (r + 1) → Fin d => countVec w = k))
        (t := (Finset.univ : Finset (Fin d)))
        (f := fun w => w (Fin.last r)) (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      ext w
      simp
    rw [hfib, Finset.sum_mul]
    have hterm (a : Fin d) :
        (Finset.univ.filter (fun w : Fin (r + 1) → Fin d =>
            countVec w = k ∧ w (Fin.last r) = a)).card *
          (∏ b : Fin d, Nat.factorial (k b)) =
        k a * Nat.factorial r := by
      by_cases hka : k a = 0
      · have hempty :
            Finset.univ.filter (fun w : Fin (r + 1) → Fin d =>
              countVec w = k ∧ w (Fin.last r) = a) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hwk, hlast⟩
          have hmem : Fin.last r ∈ Finset.univ.filter (fun s : Fin (r + 1) => w s = a) := by
            simp [hlast]
          have hpos : 0 < countVec w a := Finset.card_pos.mpr ⟨Fin.last r, hmem⟩
          rw [hwk] at hpos
          omega
        rw [hempty, Finset.card_empty, zero_mul, hka, zero_mul]
      · let k' : Fin d → ℕ := Function.update k a (k a - 1)
        have hk'_sum : ∑ b : Fin d, k' b = r := by
          have h1 := Finset.add_sum_erase (s := Finset.univ) (f := k) (Finset.mem_univ a)
          have h2 := Finset.add_sum_erase (s := Finset.univ) (f := k') (Finset.mem_univ a)
          have hrest : ∑ b ∈ Finset.univ.erase a, k' b = ∑ b ∈ Finset.univ.erase a, k b :=
            Finset.sum_congr rfl fun b hb => Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
          have hka' : k' a = k a - 1 := Function.update_self a _ k
          omega
        have hbij :
            (Finset.univ.filter (fun w : Fin (r + 1) → Fin d =>
                countVec w = k ∧ w (Fin.last r) = a)).card =
              (Finset.univ.filter (fun w' : Fin r → Fin d => countVec w' = k')).card := by
          refine Finset.card_bij (fun w _ => fun i : Fin r => w i.castSucc) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            ext b
            have hcnt : countVec w b =
                countVec (fun i : Fin r => w i.castSucc) b + if w (Fin.last r) = b then 1 else 0 := by
              dsimp only [countVec]
              have hcard := Finset.sum_boole (R := ℕ) (s := Finset.univ) (p := fun s : Fin (r + 1) => w s = b)
              have hcard' := Finset.sum_boole (R := ℕ) (s := Finset.univ) (p := fun i : Fin r => w i.castSucc = b)
              have hsum : (∑ s : Fin (r + 1), if w s = b then (1 : ℕ) else 0) =
                  (∑ i : Fin r, if w i.castSucc = b then 1 else 0) +
                    if w (Fin.last r) = b then 1 else 0 := Fin.sum_univ_castSucc _
              simp only [Nat.cast_id] at hcard hcard'
              omega
            rw [hw.1, hw.2] at hcnt
            by_cases hba : b = a
            · subst hba
              simp only [k', Function.update_self, ↓reduceIte] at hcnt ⊢
              omega
            · have hne : a ≠ b := Ne.symm hba
              simp only [k', Function.update_of_ne hba, ite_eq_right_iff.mpr (fun h => absurd h hne)] at hcnt ⊢
              omega
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
            funext s
            refine Fin.lastCases ?_ (fun i => congrFun heq i) s
            rw [hw₁.2, hw₂.2]
          · intro w' hw'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
            refine ⟨Fin.snoc (α := fun _ => Fin d) w' a, ?_, by funext i; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, and_true]
            ext b
            have hcnt : countVec (Fin.snoc (α := fun _ => Fin d) w' a) b =
                countVec w' b + if a = b then 1 else 0 := by
              dsimp only [countVec]
              have hcard := Finset.sum_boole (R := ℕ) (s := Finset.univ)
                (p := fun s : Fin (r + 1) => Fin.snoc (α := fun _ => Fin d) w' a s = b)
              have hcard' := Finset.sum_boole (R := ℕ) (s := Finset.univ) (p := fun i : Fin r => w' i = b)
              have hsum : (∑ s : Fin (r + 1), if Fin.snoc (α := fun _ => Fin d) w' a s = b then (1 : ℕ) else 0) =
                  (∑ i : Fin r, if w' i = b then 1 else 0) +
                    if a = b then 1 else 0 := by
                rw [Fin.sum_univ_castSucc]
                simp
              simp only [Nat.cast_id] at hcard hcard'
              omega
            rw [hcnt, hw']
            by_cases hba : b = a
            · subst hba
              simp only [k', Function.update_self, ↓reduceIte]
              omega
            · have hne : a ≠ b := Ne.symm hba
              simp only [k', Function.update_of_ne hba, ite_eq_right_iff.mpr (fun h => absurd h hne), add_zero]
        have hprod : ∏ b : Fin d, Nat.factorial (k b) =
            k a * ∏ b : Fin d, Nat.factorial (k' b) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase (s := Finset.univ) (f := fun b => Nat.factorial (k' b)) (Finset.mem_univ a)]
          have hrest : ∏ b ∈ Finset.univ.erase a, Nat.factorial (k b) =
              ∏ b ∈ Finset.univ.erase a, Nat.factorial (k' b) :=
            Finset.prod_congr rfl fun b hb => by
              dsimp only [k']
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
          have hfac : Nat.factorial (k a) = k a * Nat.factorial (k a - 1) := by
            cases h : k a with
            | zero => omega
            | succ n => simp [Nat.factorial_succ]
          have hka' : k' a = k a - 1 := Function.update_self a _ k
          rw [hrest, hka', hfac, mul_assoc]
        rw [hbij, hprod, ← mul_assoc, mul_comm _ (k a), mul_assoc, ih k' hk'_sum]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hk, Nat.factorial_succ]

/-- Minimality of `(u!)^d` among `∏ a, (k a)!` with `∑ k = d * u`. -/
private theorem prod_fac_ge_balanced (d u : ℕ) (k : Fin d → ℕ)
    (hk : ∑ a : Fin d, k a = d * u) :
    (Nat.factorial u) ^ d ≤ ∏ a : Fin d, Nat.factorial (k a) := by
  suffices h : ∀ E : ℕ, ∀ k : Fin d → ℕ, ∑ a : Fin d, k a = d * u →
      ∑ a : Fin d, k a * k a = E → (Nat.factorial u) ^ d ≤ ∏ a : Fin d, Nat.factorial (k a) by
    exact h _ k hk rfl
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro k hk hE
    by_cases heq : ∀ a : Fin d, k a = u
    · simp [heq]
    · have hex_gt : ∃ i : Fin d, u < k i := by
        by_contra hno
        have hle : ∀ a : Fin d, k a ≤ u := fun a => Nat.le_of_not_lt fun h => hno ⟨a, h⟩
        have hne : ∃ a : Fin d, k a < u := by
          by_contra h2
          apply heq
          intro a
          have hge : u ≤ k a := Nat.le_of_not_lt fun h => h2 ⟨a, h⟩
          exact le_antisymm (hle a) hge
        rcases hne with ⟨a0, ha0⟩
        have hlt : ∑ a : Fin d, k a < ∑ _a : Fin d, u :=
          Finset.sum_lt_sum (fun a _ => hle a) ⟨a0, Finset.mem_univ _, ha0⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
        omega
      have hex_lt : ∃ j : Fin d, k j < u := by
        by_contra hno
        have hge : ∀ a : Fin d, u ≤ k a := fun a => Nat.le_of_not_lt fun h => hno ⟨a, h⟩
        rcases hex_gt with ⟨i0, hi0⟩
        have hgt : ∑ _a : Fin d, u < ∑ a : Fin d, k a :=
          Finset.sum_lt_sum (fun a _ => hge a) ⟨i0, Finset.mem_univ _, hi0⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt
        omega
      rcases hex_gt with ⟨i, hi⟩
      rcases hex_lt with ⟨j, hj⟩
      have hij : i ≠ j := fun h => by subst h; omega
      let k' : Fin d → ℕ := Function.update (Function.update k i (k i - 1)) j (k j + 1)
      have hk'i : k' i = k i - 1 := by
        simp [k', Function.update_of_ne hij]
      have hk'j : k' j = k j + 1 := by
        simp [k']
      have hk'_other : ∀ a, a ≠ i → a ≠ j → k' a = k a := fun a hai haj => by
        simp [k', Function.update_of_ne haj, Function.update_of_ne hai]
      let rest : Finset (Fin d) := (Finset.univ.erase i).erase j
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      have hsplit_sum (f : Fin d → ℕ) :
          ∑ a : Fin d, f a = f i + f j + ∑ a ∈ rest, f a := by
        have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase (Finset.univ.erase i) f hj_mem
        dsimp only [rest]
        omega
      have hsplit_prod (f : Fin d → ℕ) :
          ∏ a : Fin d, f a = f i * f j * ∏ a ∈ rest, f a := by
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) f hj_mem, mul_assoc]
      have hrest_k : ∑ a ∈ rest, k' a = ∑ a ∈ rest, k a :=
        Finset.sum_congr rfl fun a ha => by
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          exact hk'_other a hai haj
      have hrest_sq : ∑ a ∈ rest, k' a * k' a = ∑ a ∈ rest, k a * k a :=
        Finset.sum_congr rfl fun a ha => by
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [hk'_other a hai haj]
      have hrest_fac : ∏ a ∈ rest, Nat.factorial (k' a) = ∏ a ∈ rest, Nat.factorial (k a) :=
        Finset.prod_congr rfl fun a ha => by
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [hk'_other a hai haj]
      have hk'_sum : ∑ a : Fin d, k' a = d * u := by
        rw [hsplit_sum k', hk'i, hk'j, hrest_k]
        have := hsplit_sum k
        omega
      have hE_lt : ∑ a : Fin d, k' a * k' a < E := by
        rw [← hE, hsplit_sum (fun a => k' a * k' a), hsplit_sum (fun a => k a * k a),
            hk'i, hk'j, hrest_sq]
        have : (k i - 1) * (k i - 1) + (k j + 1) * (k j + 1) < k i * k i + k j * k j := by
          have hki1 : 1 ≤ k i := by omega
          zify [hki1]
          nlinarith
        omega
      have hfac_le : ∏ a : Fin d, Nat.factorial (k' a) ≤ ∏ a : Fin d, Nat.factorial (k a) := by
        rw [hsplit_prod (fun a => Nat.factorial (k' a)), hsplit_prod (fun a => Nat.factorial (k a)),
            hk'i, hk'j, hrest_fac]
        refine Nat.mul_le_mul_right _ ?_
        have h1 : Nat.factorial (k i) = k i * Nat.factorial (k i - 1) := by
          cases h : k i with
          | zero => omega
          | succ n => simp [Nat.factorial_succ]
        have h2 : Nat.factorial (k j + 1) = (k j + 1) * Nat.factorial (k j) :=
          Nat.factorial_succ _
        rw [h1, h2]
        have hmul : k j + 1 ≤ k i := by omega
        calc Nat.factorial (k i - 1) * ((k j + 1) * Nat.factorial (k j))
            = (k j + 1) * (Nat.factorial (k i - 1) * Nat.factorial (k j)) := by ring
          _ ≤ k i * (Nat.factorial (k i - 1) * Nat.factorial (k j)) := Nat.mul_le_mul_right _ hmul
          _ = k i * Nat.factorial (k i - 1) * Nat.factorial (k j) := by ring
      exact le_trans (ih _ hE_lt k' hk'_sum rfl) hfac_le

private theorem poly_loss_bound (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : d ∣ r) :
    d ^ r * (∏ j ∈ Finset.range d, Nat.factorial (r / d + j)) ≤
      (r + 1) ^ d * (r + d) ^ (d * (d - 1) / 2) *
        (Nat.factorial r * ∏ j ∈ Finset.range d, Nat.factorial j) := by
  let u := r / d
  have hdu : d * u = r := Nat.mul_div_cancel' hdr
  have hu_le : u ≤ r := by
    have : 1 * u ≤ d * u := Nat.mul_le_mul_right u hd
    omega
  -- Inequality 1: d^r * (u!)^d ≤ (r + 1)^d * r!
  have hineq1 : d ^ r * (Nat.factorial u) ^ d ≤ (r + 1) ^ d * Nat.factorial r := by
    let Ks := Fintype.piFinset (fun _ : Fin d => Finset.range (r + 1))
    have hcard_Ks : Ks.card = (r + 1) ^ d := by simp [Ks]
    have hwords : d ^ r = ∑ k ∈ Ks,
        (Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin r → Fin d))) (t := Ks)
        (f := countVec) (fun w _ => by
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          intro a
          rw [Finset.mem_range]
          have hle : countVec w a ≤ ∑ b, countVec w b :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          rw [sum_countVec] at hle
          omega)
      simpa using h1
    rw [hwords, Finset.sum_mul]
    calc ∑ k ∈ Ks, (Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k)).card *
            (Nat.factorial u) ^ d
        ≤ ∑ _k ∈ Ks, Nat.factorial r := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : ∑ a : Fin d, k a = r
          · calc (Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k)).card *
                    (Nat.factorial u) ^ d
                ≤ (Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k)).card *
                    (∏ a : Fin d, Nat.factorial (k a)) :=
                  Nat.mul_le_mul_left _ (prod_fac_ge_balanced d u k (by omega))
              _ = Nat.factorial r := card_words_with_count_mul_prod_fac r d k hk
          · have hempty : Finset.univ.filter (fun w : Fin r → Fin d => countVec w = k) = ∅ := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro hwk
              apply hk
              rw [← hwk]
              exact sum_countVec w
            rw [hempty, Finset.card_empty, zero_mul]
            exact Nat.zero_le _
      _ = (r + 1) ^ d * Nat.factorial r := by
          rw [Finset.sum_const, smul_eq_mul, hcard_Ks]
  -- Inequality 2: ∏ j < d, (u + j)! ≤ (u!)^d * (r + d)^(d*(d-1)/2) * ∏ j < d, j!
  have hineq2 :
      ∏ j ∈ Finset.range d, Nat.factorial (u + j) ≤
        (Nat.factorial u) ^ d * (r + d) ^ (d * (d - 1) / 2) *
          ∏ j ∈ Finset.range d, Nat.factorial j := by
    have hstep (j : ℕ) (hj : j < d) :
        Nat.factorial (u + j) ≤ Nat.factorial u * (r + d) ^ j * Nat.factorial j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : Nat.factorial (u + (j + 1)) = (u + j + 1) * Nat.factorial (u + j) := by
          rw [← Nat.add_assoc]; exact Nat.factorial_succ _
        have hle1 : u + j + 1 ≤ r + d := by omega
        have hle2 : Nat.factorial j ≤ Nat.factorial (j + 1) :=
          Nat.factorial_le (Nat.le_succ j)
        rw [h1]
        calc (u + j + 1) * Nat.factorial (u + j)
            ≤ (r + d) * (Nat.factorial u * (r + d) ^ j * Nat.factorial j) :=
              Nat.mul_le_mul hle1 (ih (by omega))
          _ = Nat.factorial u * (r + d) ^ (j + 1) * Nat.factorial j := by ring
          _ ≤ Nat.factorial u * (r + d) ^ (j + 1) * Nat.factorial (j + 1) :=
              Nat.mul_le_mul_left _ hle2
    calc ∏ j ∈ Finset.range d, Nat.factorial (u + j)
        ≤ ∏ j ∈ Finset.range d, (Nat.factorial u * (r + d) ^ j * Nat.factorial j) :=
          Finset.prod_le_prod fun j hj => hstep j (Finset.mem_range.mp hj)
      _ = (∏ _j ∈ Finset.range d, Nat.factorial u) *
            (∏ j ∈ Finset.range d, (r + d) ^ j) *
            (∏ j ∈ Finset.range d, Nat.factorial j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (Nat.factorial u) ^ d * (r + d) ^ (d * (d - 1) / 2) *
            ∏ j ∈ Finset.range d, Nat.factorial j := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
              Finset.sum_range_id]
  have hpos : 0 < (Nat.factorial u) ^ d := pow_pos (Nat.factorial_pos u) d
  have hmul :
      (Nat.factorial u) ^ d * (d ^ r * ∏ j ∈ Finset.range d, Nat.factorial (u + j)) ≤
        (Nat.factorial u) ^ d * ((r + 1) ^ d * (r + d) ^ (d * (d - 1) / 2) *
          (Nat.factorial r * ∏ j ∈ Finset.range d, Nat.factorial j)) := by
    calc (Nat.factorial u) ^ d * (d ^ r * ∏ j ∈ Finset.range d, Nat.factorial (u + j))
        = (d ^ r * (Nat.factorial u) ^ d) * ∏ j ∈ Finset.range d, Nat.factorial (u + j) := by ring
      _ ≤ ((r + 1) ^ d * Nat.factorial r) *
            ((Nat.factorial u) ^ d * (r + d) ^ (d * (d - 1) / 2) *
              ∏ j ∈ Finset.range d, Nat.factorial j) :=
          Nat.mul_le_mul hineq1 hineq2
      _ = (Nat.factorial u) ^ d * ((r + 1) ^ d * (r + d) ^ (d * (d - 1) / 2) *
            (Nat.factorial r * ∏ j ∈ Finset.range d, Nat.factorial j)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-! ### Part B: Rectangular Ballot Tableaux & Exact Count via First-Collision Reflection + Vandermonde -/

private def countUpTo {r d : ℕ} (w : Fin r → Fin d) (t : ℕ) (a : Fin d) : ℕ :=
  (Finset.univ.filter (fun s : Fin r => s.val < t ∧ w s = a)).card

private def walkPos {r d : ℕ} (w : Fin r → Fin d) (t : ℕ) (a : Fin d) : ℕ :=
  countUpTo w t a + (d - 1 - a.val)

private theorem countUpTo_zero {r d : ℕ} (w : Fin r → Fin d) (a : Fin d) :
    countUpTo w 0 a = 0 := by
  simp [countUpTo]

private theorem countUpTo_full {r d : ℕ} (w : Fin r → Fin d) (a : Fin d) :
    countUpTo w r a = countVec w a := by
  dsimp only [countUpTo, countVec]
  congr 1
  ext s
  simp

private theorem countUpTo_succ {r d : ℕ} (w : Fin r → Fin d) (t : ℕ) (ht : t < r) (a : Fin d) :
    countUpTo w (t + 1) a = countUpTo w t a + if w ⟨t, ht⟩ = a then 1 else 0 := by
  dsimp only [countUpTo]
  by_cases h : w ⟨t, ht⟩ = a
  · rw [if_pos h]
    have hins : Finset.univ.filter (fun s : Fin r => s.val < t + 1 ∧ w s = a) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin r => s.val < t ∧ w s = a)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hw⟩
        by_cases hst : s.val = t
        · exact Or.inl hst
        · exact Or.inr ⟨by omega, hw⟩
      · rintro (hst | ⟨hlt, hw⟩)
        · have hs : s = ⟨t, ht⟩ := Fin.ext hst
          exact ⟨by omega, by rw [hs, h]⟩
        · exact ⟨by omega, hw⟩
    have hnot : (⟨t, ht⟩ : Fin r) ∉ Finset.univ.filter (fun s : Fin r => s.val < t ∧ w s = a) := by
      simp
    rw [hins, Finset.card_insert_of_notMem hnot]
  · rw [if_neg h, add_zero]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hw⟩
      refine ⟨?_, hw⟩
      by_contra hge
      have hst : s = ⟨t, ht⟩ := Fin.ext (show s.val = t by omega)
      rw [hst] at hw
      exact h hw
    · rintro ⟨hlt, hw⟩
      exact ⟨by omega, hw⟩

private def ballotSet (d u : ℕ) : Finset (Fin (d * u) → Fin d) :=
  Finset.univ.filter (fun w =>
    (∀ a : Fin d, countVec w a = u) ∧
    (∀ t : Fin (d * u + 1), ∀ a b : Fin d, a < b → walkPos w t.val b < walkPos w t.val a))

private def walksTo (d u : ℕ) (σ : Equiv.Perm (Fin d)) : Finset (Fin (d * u) → Fin d) :=
  Finset.univ.filter (fun w =>
    ∀ a : Fin d, walkPos w (d * u) a = u + (d - 1 - (σ a).val))

/-- Exact Vandermonde-Pochhammer identity for each permutation `σ`. -/
private theorem card_walksTo_mul_z (d u : ℕ) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin d)) :
    ((walksTo d u σ).card : ℤ) * (∏ j ∈ Finset.range d, (Nat.factorial (u + j) : ℤ)) =
      (Nat.factorial (d * u) : ℤ) *
        ∏ a : Fin d, (descPochhammer ℤ (σ a).val).eval ((u + a.val : ℕ) : ℤ) := by
  have hz_eq : (∏ j ∈ Finset.range d, (Nat.factorial (u + j) : ℤ)) =
      ∏ a : Fin d, (Nat.factorial (u + a.val) : ℤ) :=
    (Fin.prod_univ_eq_prod_range (fun j => (Nat.factorial (u + j) : ℤ)) d).symm
  rw [hz_eq]
  by_cases hvalid : ∀ a : Fin d, (σ a).val ≤ u + a.val
  · let k : Fin d → ℕ := fun a => u + a.val - (σ a).val
    have hwalks_eq : walksTo d u σ = Finset.univ.filter (fun w => countVec w = k) := by
      ext w
      simp only [walksTo, Finset.mem_filter, Finset.mem_univ, true_and, walkPos, countUpTo_full]
      constructor
      · intro hw
        ext a
        have ha := hw a
        have h1 := a.isLt
        have h2 := (σ a).isLt
        have h3 := hvalid a
        dsimp only [k]
        omega
      · intro hw a
        have ha : countVec w a = k a := congrFun hw a
        have h1 := a.isLt
        have h2 := (σ a).isLt
        have h3 := hvalid a
        dsimp only [k] at ha
        omega
    have hk_sum : ∑ a : Fin d, k a = d * u := by
      have h1 : ∑ a : Fin d, (k a + (σ a).val) = ∑ a : Fin d, (u + a.val) :=
        Finset.sum_congr rfl fun a _ => by
          have := hvalid a
          dsimp only [k]
          omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have hperm : ∑ a : Fin d, (σ a).val = ∑ a : Fin d, a.val :=
        Equiv.sum_comp σ (fun a : Fin d => a.val)
      have hconst : ∑ _a : Fin d, u = d * u := by simp [mul_comm]
      omega
    have hfac_split (a : Fin d) :
        (Nat.factorial (u + a.val) : ℤ) =
          (Nat.factorial (k a) : ℤ) *
            (descPochhammer ℤ (σ a).val).eval ((u + a.val : ℕ) : ℤ) := by
      rw [descPochhammer_eval_eq_descFactorial ℤ (u + a.val) (σ a).val]
      have hnat : Nat.factorial (u + a.val) =
          Nat.factorial (k a) * (u + a.val).descFactorial (σ a).val := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (u + a.val) (σ a).val
        have h2 := Nat.choose_mul_factorial_mul_factorial (hvalid a)
        dsimp only [k]
        calc Nat.factorial (u + a.val)
            = (u + a.val).choose (σ a).val * (σ a).val.factorial * (u + a.val - (σ a).val).factorial :=
              h2.symm
          _ = (u + a.val - (σ a).val).factorial * ((σ a).val.factorial * (u + a.val).choose (σ a).val) := by
              ring
          _ = (u + a.val - (σ a).val).factorial * (u + a.val).descFactorial (σ a).val := by
              rw [h1]
      exact_mod_cast hnat
    have hprod_z : ∏ a : Fin d, (Nat.factorial (u + a.val) : ℤ) =
        (∏ a : Fin d, (Nat.factorial (k a) : ℤ)) *
          ∏ a : Fin d, (descPochhammer ℤ (σ a).val).eval ((u + a.val : ℕ) : ℤ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => hfac_split a
    rw [hwalks_eq, hprod_z, ← mul_assoc]
    have hcard_mul := card_words_with_count_mul_prod_fac (d * u) d k hk_sum
    have hcard_z : ((Finset.univ.filter (fun w : Fin (d * u) → Fin d => countVec w = k)).card : ℤ) *
        (∏ a : Fin d, (Nat.factorial (k a) : ℤ)) = (Nat.factorial (d * u) : ℤ) := by
      exact_mod_cast hcard_mul
    rw [hcard_z]
  · push_neg at hvalid
    rcases hvalid with ⟨a0, ha0⟩
    have hempty : walksTo d u σ = ∅ := by
      ext w
      simp only [walksTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, walkPos, countUpTo_full]
      intro hw
      have h1 := hw a0
      have hlt1 := a0.isLt
      have hlt2 := (σ a0).isLt
      omega
    have hzero : (descPochhammer ℤ (σ a0).val).eval ((u + a0.val : ℕ) : ℤ) = 0 := by
      rw [descPochhammer_eval_eq_descFactorial ℤ (u + a0.val) (σ a0).val,
          Nat.descFactorial_eq_zero_iff_lt.mpr ha0, Nat.cast_zero]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul,
        Finset.prod_eq_zero (Finset.mem_univ a0) hzero, mul_zero]

/-- Signed walk sum equals `ballotSet.card` via first-collision reflection involution. -/
private theorem signed_walks_eq_ballot (d u : ℕ) (hd : 1 ≤ d) :
    ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((walksTo d u σ).card : ℤ) =
      ((ballotSet d u).card : ℤ) := by
  let All : Finset (Equiv.Perm (Fin d) × (Fin (d * u) → Fin d)) :=
    Finset.univ.filter (fun p => p.2 ∈ walksTo d u p.1)
  have hlhs :
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((walksTo d u σ).card : ℤ) =
        ∑ p ∈ All, ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := All) (t := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (g := Prod.fst) (fun _ _ => Finset.mem_univ _)
      (f := fun p => ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcard : (All.filter (fun p => p.1 = σ)).card = (walksTo d u σ).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · intro w hw
        exact ⟨(σ, w), by simp [All, hw], rfl⟩
    have hconst : ∑ p ∈ All.filter (fun p => p.1 = σ), ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) =
        ∑ _p ∈ All.filter (fun p => p.1 = σ), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  rw [hlhs]
  let isGood : (Fin (d * u) → Fin d) → Prop := fun w =>
    ∀ t : Fin (d * u + 1), ∀ a b : Fin d, a < b → walkPos w t.val b < walkPos w t.val a
  have hsplit := (Finset.sum_filter_add_sum_filter_not All (fun p => isGood p.2)
    (fun p => ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ))).symm
  rw [hsplit]
  -- Good part equals ballotSet.card (since good forces σ = 1)
  have hgood : ∑ p ∈ All.filter (fun p => isGood p.2), ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) =
      ((ballotSet d u).card : ℤ) := by
    have hσ1 : ∀ p ∈ All.filter (fun p => isGood p.2), p.1 = 1 := by
      intro p hp
      simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, walksTo] at hp
      have hstrict : StrictAnti (fun a : Fin d => walkPos p.2 (d * u) a) := fun a b hab =>
        hp.2 ⟨d * u, Nat.lt_succ_self _⟩ a b hab
      have hσ_mono : StrictMono (fun a : Fin d => (p.1 a).val) := fun a b hab => by
        dsimp only
        have hlt : walkPos p.2 (d * u) b < walkPos p.2 (d * u) a := hstrict hab
        rw [hp.1 a, hp.1 b] at hlt
        have ha := (p.1 a).isLt
        have hb := (p.1 b).isLt
        omega
      -- A strictly monotone bijection Fin d → Fin d is the identity
      ext a
      have hle : ∀ x : Fin d, x.val ≤ (p.1 x).val := by
        intro x
        induction hx : x.val using Nat.strong_induction_on generalizing x with
        | ind m ihm =>
          cases m with
          | zero => omega
          | succ m =>
            let y : Fin d := ⟨m, by omega⟩
            have hyx : y < x := by show m < x.val; omega
            have h1 := ihm m (by omega) y rfl
            have h2 := hσ_mono hyx
            dsimp only at h2
            omega
      have hsum : ∑ x : Fin d, (p.1 x).val = ∑ x : Fin d, x.val :=
        Equiv.sum_comp p.1 (fun x : Fin d => x.val)
      by_contra hne
      have hgt : a.val < (p.1 a).val := lt_of_le_of_ne (hle a) (Ne.symm hne)
      have hslt : ∑ x : Fin d, x.val < ∑ x : Fin d, (p.1 x).val :=
        Finset.sum_lt_sum (fun x _ => hle x) ⟨a, Finset.mem_univ _, hgt⟩
      omega
    have hconst : ∑ p ∈ All.filter (fun p => isGood p.2), ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) =
        ∑ _p ∈ All.filter (fun p => isGood p.2), (1 : ℤ) :=
      Finset.sum_congr rfl fun p hp => by rw [hσ1 p hp]; simp
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      have h1 := hσ1 p hp
      simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, walksTo] at hp
      rw [h1] at hp
      simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a => ?_, hp.2⟩
      have ha := hp.1 a
      simp only [walkPos, countUpTo_full, Equiv.Perm.coe_one, id_eq] at ha
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext ((hσ1 p₁ hp₁).trans (hσ1 p₂ hp₂).symm) heq
    · intro w hw
      simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨(1, w), ?_, rfl⟩
      simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, walksTo]
      refine ⟨fun a => ?_, hw.2⟩
      simp only [walkPos, countUpTo_full, Equiv.Perm.coe_one, id_eq, hw.1 a]
  -- Bad part cancels to 0 by sign-reversing first-collision involution
  have hbad : ∑ p ∈ All.filter (fun p => ¬ isGood p.2), ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) = 0 := by
    let Bad := All.filter (fun p => ¬ isGood p.2)
    -- For every bad walk w, find first collision time t0 and unique colliding pair (a, b)
    have hcoll (w : Fin (d * u) → Fin d) (hw : ¬ isGood w) :
        ∃ t0 : ℕ, t0 ≤ d * u ∧
          (∀ t < t0, ∀ a b : Fin d, a < b → walkPos w t b < walkPos w t a) ∧
          (∃! ab : Fin d × Fin d, ab.1 < ab.2 ∧ walkPos w t0 ab.1 = walkPos w t0 ab.2) := by
      have hex : ∃ t : ℕ, t ≤ d * u ∧ ¬ (∀ a b : Fin d, a < b → walkPos w t b < walkPos w t a) := by
        by_contra h
        apply hw
        intro t a b hab
        by_contra hle
        exact h ⟨t.val, Nat.lt_succ_iff.mp t.isLt, fun hall => hle (hall a b hab)⟩
      set t0 := Nat.find hex
      have ht0_spec : t0 ≤ d * u ∧ ¬ (∀ a b : Fin d, a < b → walkPos w t0 b < walkPos w t0 a) :=
        Nat.find_spec hex
      have ht0_min : ∀ t < t0, ∀ a b : Fin d, a < b → walkPos w t b < walkPos w t a := by
        intro t ht a b hab
        by_contra hle
        exact Nat.find_min hex ht ⟨le_trans (le_of_lt ht) ht0_spec.1, fun hall => hle (hall a b hab)⟩
      have ht0_pos : 0 < t0 := by
        by_contra hz
        have ht0z : t0 = 0 := by omega
        apply ht0_spec.2
        intro a b hab
        rw [ht0z]
        simp only [walkPos, countUpTo_zero, zero_add]
        have ha := a.isLt
        have hb := b.isLt
        have hab' : a.val < b.val := hab
        omega
      have ht0_pred : t0 - 1 < d * u := by omega
      let s : Fin d := w ⟨t0 - 1, ht0_pred⟩
      have hstep_pos (x : Fin d) :
          walkPos w t0 x = walkPos w (t0 - 1) x + if s = x then 1 else 0 := by
        have ht0_eq : t0 = (t0 - 1) + 1 := by omega
        conv_lhs => rw [ht0_eq]
        simp only [walkPos, countUpTo_succ w (t0 - 1) ht0_pred x, s]
        omega
      have hex_pair : ∃ a b : Fin d, a < b ∧ walkPos w t0 a = walkPos w t0 b := by
        by_contra hno
        apply ht0_spec.2
        intro a b hab
        have hprev := ht0_min (t0 - 1) (by omega) a b hab
        have ha := hstep_pos a
        have hb := hstep_pos b
        have hne : walkPos w t0 a ≠ walkPos w t0 b := fun he => hno ⟨a, b, hab, he⟩
        by_cases hsa : s = a
        · rw [if_pos hsa] at ha
          by_cases hsb : s = b
          · exact absurd (hsa.symm.trans hsb) (ne_of_lt hab)
          · rw [if_neg hsb] at hb; omega
        · rw [if_neg hsa] at ha
          by_cases hsb : s = b
          · rw [if_pos hsb] at hb; omega
          · rw [if_neg hsb] at hb; omega
      rcases hex_pair with ⟨a0, b0, hab0, heq0⟩
      refine ⟨t0, ht0_spec.1, ht0_min, ⟨(a0, b0), ⟨hab0, heq0⟩, ?_⟩⟩
      rintro ⟨a1, b1⟩ ⟨hab1, heq1⟩
      dsimp only at hab1 heq1
      have hprev0 := ht0_min (t0 - 1) (by omega) a0 b0 hab0
      have hprev1 := ht0_min (t0 - 1) (by omega) a1 b1 hab1
      have ha0 := hstep_pos a0
      have hb0 := hstep_pos b0
      have ha1 := hstep_pos a1
      have hb1 := hstep_pos b1
      have hs_b0 : s = b0 := by
        by_contra hne
        rw [if_neg hne, add_zero] at hb0
        by_cases hsa : s = a0
        · rw [if_pos hsa] at ha0; omega
        · rw [if_neg hsa, add_zero] at ha0; omega
      have hs_b1 : s = b1 := by
        by_contra hne
        rw [if_neg hne, add_zero] at hb1
        by_cases hsa : s = a1
        · rw [if_pos hsa] at ha1; omega
        · rw [if_neg hsa, add_zero] at ha1; omega
      have hb_eq : b1 = b0 := hs_b1.symm.trans hs_b0
      have hne_sa0 : s ≠ a0 := by rw [hs_b0]; exact ne_of_gt hab0
      have hne_sa1 : s ≠ a1 := by rw [hs_b1]; exact ne_of_gt hab1
      have hpos_a : walkPos w (t0 - 1) a1 = walkPos w (t0 - 1) a0 := by
        rw [if_neg hne_sa0, add_zero] at ha0
        rw [if_neg hne_sa1, add_zero] at ha1
        rw [if_pos hs_b0] at hb0
        rw [if_pos hs_b1] at hb1
        rw [hb_eq] at hb1 heq1
        omega
      have ha_eq : a1 = a0 := by
        rcases lt_trichotomy a1 a0 with hlt | heq | hgt
        · have := ht0_min (t0 - 1) (by omega) a1 a0 hlt; omega
        · exact heq
        · have := ht0_min (t0 - 1) (by omega) a0 a1 hgt; omega
      exact Prod.ext ha_eq hb_eq
    -- Define the involution Φ on Bad
    let reflTime (w : Fin (d * u) → Fin d) : ℕ :=
      if hw : ¬ isGood w then (hcoll w hw).choose else 0
    let reflPair (w : Fin (d * u) → Fin d) : Fin d × Fin d :=
      if hw : ¬ isGood w then (hcoll w hw).choose_spec.2.2.choose else (⟨0, hd⟩, ⟨0, hd⟩)
    let reflWalk (t0 : ℕ) (a b : Fin d) (w : Fin (d * u) → Fin d) : Fin (d * u) → Fin d :=
      fun s => if s.val < t0 then w s else Equiv.swap a b (w s)
    let Φ : Equiv.Perm (Fin d) × (Fin (d * u) → Fin d) →
        Equiv.Perm (Fin d) × (Fin (d * u) → Fin d) := fun p =>
      let ab := reflPair p.2
      (p.1 * Equiv.swap ab.1 ab.2, reflWalk (reflTime p.2) ab.1 ab.2 p.2)
    have hrefl_prefix (t0 : ℕ) (a b : Fin d) (w : Fin (d * u) → Fin d) (t : ℕ) (ht : t ≤ t0)
        (x : Fin d) : walkPos (reflWalk t0 a b w) t x = walkPos w t x := by
      simp only [walkPos, countUpTo]
      congr 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reflWalk]
      constructor
      · rintro ⟨hlt, hw⟩
        have hlt0 : s.val < t0 := lt_of_lt_of_le hlt ht
        rw [if_pos hlt0] at hw
        exact ⟨hlt, hw⟩
      · rintro ⟨hlt, hw⟩
        have hlt0 : s.val < t0 := lt_of_lt_of_le hlt ht
        rw [if_pos hlt0]
        exact ⟨hlt, hw⟩
    have hrefl_end (t0 : ℕ) (ht0 : t0 ≤ d * u) (a b : Fin d) (w : Fin (d * u) → Fin d)
        (heq : walkPos w t0 a = walkPos w t0 b) (x : Fin d) :
        walkPos (reflWalk t0 a b w) (d * u) x = walkPos w (d * u) (Equiv.swap a b x) := by
      -- Split countVec into s < t0 and s ≥ t0
      have hsplit_cnt (v : Fin (d * u) → Fin d) (y : Fin d) :
          countVec v y = countUpTo v t0 y +
            (Finset.univ.filter (fun s : Fin (d * u) => t0 ≤ s.val ∧ v s = y)).card := by
        dsimp only [countVec, countUpTo]
        have hu : Finset.univ.filter (fun s : Fin (d * u) => v s = y) =
            (Finset.univ.filter (fun s : Fin (d * u) => s.val < t0 ∧ v s = y)) ∪
            (Finset.univ.filter (fun s : Fin (d * u) => t0 ≤ s.val ∧ v s = y)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases h : s.val < t0 <;> [exact ⟨fun hv => Or.inl ⟨h, hv⟩, fun hc => hc.elim And.right And.right⟩;
            exact ⟨fun hv => Or.inr ⟨by omega, hv⟩, fun hc => hc.elim And.right And.right⟩]
        have hdisj : Disjoint
            (Finset.univ.filter (fun s : Fin (d * u) => s.val < t0 ∧ v s = y))
            (Finset.univ.filter (fun s : Fin (d * u) => t0 ≤ s.val ∧ v s = y)) := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
        rw [hu, Finset.card_union_of_disjoint hdisj]
      have htail :
          (Finset.univ.filter (fun s : Fin (d * u) => t0 ≤ s.val ∧ reflWalk t0 a b w s = x)).card =
          (Finset.univ.filter (fun s : Fin (d * u) => t0 ≤ s.val ∧ w s = Equiv.swap a b x)).card := by
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, reflWalk]
        constructor
        · rintro ⟨hge, hw⟩
          have hnot : ¬ s.val < t0 := by omega
          rw [if_neg hnot] at hw
          refine ⟨hge, ?_⟩
          have := congrArg (Equiv.swap a b) hw
          simpa using this
        · rintro ⟨hge, hw⟩
          have hnot : ¬ s.val < t0 := by omega
          rw [if_neg hnot, hw]
          exact ⟨hge, by simp⟩
      have hpref : walkPos (reflWalk t0 a b w) t0 x = walkPos w t0 (Equiv.swap a b x) := by
        rw [hrefl_prefix t0 a b w t0 le_rfl x]
        by_cases hxa : x = a
        · subst hxa; simpa using heq
        · by_cases hxb : x = b
          · subst hxb; simpa using heq.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      simp only [walkPos, countUpTo_full] at hpref ⊢
      have hs1 := hsplit_cnt (reflWalk t0 a b w) x
      have hs2 := hsplit_cnt w (Equiv.swap a b x)
      omega
    have hΦ_props (p : Equiv.Perm (Fin d) × (Fin (d * u) → Fin d)) (hp : p ∈ Bad) :
        Φ p ∈ Bad ∧ Φ (Φ p) = p ∧ ((Equiv.Perm.sign (Φ p).1 : ℤˣ) : ℤ) = -((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) := by
      have hnb : ¬ isGood p.2 := (Finset.mem_filter.mp hp).2
      have hwp : p.2 ∈ walksTo d u p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      let t0 := reflTime p.2
      let ab := reflPair p.2
      have ht0_eq : t0 = (hcoll p.2 hnb).choose := dif_pos hnb
      have hab_eq : ab = (hcoll p.2 hnb).choose_spec.2.2.choose := dif_pos hnb
      have ht0_le : t0 ≤ d * u := ht0_eq ▸ (hcoll p.2 hnb).choose_spec.1
      have ht0_min : ∀ t < t0, ∀ a b : Fin d, a < b → walkPos p.2 t b < walkPos p.2 t a :=
        ht0_eq ▸ (hcoll p.2 hnb).choose_spec.2.1
      have hab_spec : ab.1 < ab.2 ∧ walkPos p.2 t0 ab.1 = walkPos p.2 t0 ab.2 := by
        rw [ht0_eq, hab_eq]
        exact (hcoll p.2 hnb).choose_spec.2.2.choose_spec.1
      let w' := reflWalk t0 ab.1 ab.2 p.2
      have hnb' : ¬ isGood w' := by
        intro hg'
        have hlt := hg' ⟨t0, by omega⟩ ab.1 ab.2 hab_spec.1
        rw [hrefl_prefix t0 ab.1 ab.2 p.2 t0 le_rfl ab.2,
            hrefl_prefix t0 ab.1 ab.2 p.2 t0 le_rfl ab.1] at hlt
        omega
      have hmem' : Φ p ∈ Bad := by
        simp only [Bad, All, Finset.mem_filter, Finset.mem_univ, true_and, walksTo]
        refine ⟨fun x => ?_, hnb'⟩
        change walkPos w' (d * u) x = u + (d - 1 - ((p.1 * Equiv.swap ab.1 ab.2) x).val)
        rw [hrefl_end t0 ht0_le ab.1 ab.2 p.2 hab_spec.2 x]
        exact (Finset.mem_filter.mp hwp).2 (Equiv.swap ab.1 ab.2 x)
      -- Same first collision time and pair for w'
      have ht0' : reflTime w' = t0 := by
        rw [show reflTime w' = (hcoll w' hnb').choose from dif_pos hnb']
        have hspec' := (hcoll w' hnb').choose_spec
        let t1 := (hcoll w' hnb').choose
        rcases lt_trichotomy t1 t0 with hlt | heq | hgt
        · rcases hspec'.2.2.choose_spec.1 with ⟨hab1, heq1⟩
          have h1 := ht0_min t1 hlt _ _ hab1
          rw [hrefl_prefix t0 ab.1 ab.2 p.2 t1 (le_of_lt hlt) _,
              hrefl_prefix t0 ab.1 ab.2 p.2 t1 (le_of_lt hlt) _] at heq1
          omega
        · exact heq
        · have h1 := hspec'.2.1 t0 hgt ab.1 ab.2 hab_spec.1
          rw [hrefl_prefix t0 ab.1 ab.2 p.2 t0 le_rfl ab.2,
              hrefl_prefix t0 ab.1 ab.2 p.2 t0 le_rfl ab.1] at h1
          omega
      have hab' : reflPair w' = ab := by
        have huniq := (hcoll w' hnb').choose_spec.2.2.choose_spec.2 ab
        have h1 : ab.1 < ab.2 ∧ walkPos w' (hcoll w' hnb').choose ab.1 =
            walkPos w' (hcoll w' hnb').choose ab.2 := by
          have ht1 : (hcoll w' hnb').choose = t0 := (dif_pos hnb').symm.trans ht0'
          rw [ht1, hrefl_prefix t0 ab.1 ab.2 p.2 t0 le_rfl ab.1,
              hrefl_prefix t0 ab.1 ab.2 p.2 t0 le_rfl ab.2]
          exact hab_spec
        have h2 := huniq h1
        rw [show reflPair w' = (hcoll w' hnb').choose_spec.2.2.choose from dif_pos hnb']
        exact h2.symm
      have hinv : Φ (Φ p) = p := by
        apply Prod.ext
        · change ((p.1 * Equiv.swap ab.1 ab.2) * Equiv.swap (reflPair w').1 (reflPair w').2) = p.1
          rw [hab', mul_assoc, Equiv.swap_mul_self, mul_one]
        · funext s
          change reflWalk (reflTime w') (reflPair w').1 (reflPair w').2 w' s = p.2 s
          rw [ht0', hab']
          dsimp only [w', reflWalk]
          split_ifs <;> simp
      have hsign : ((Equiv.Perm.sign (Φ p).1 : ℤˣ) : ℤ) = -((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) := by
        change ((Equiv.Perm.sign (p.1 * Equiv.swap ab.1 ab.2) : ℤˣ) : ℤ) = _
        rw [map_mul, Equiv.Perm.sign_swap (ne_of_lt hab_spec.1)]
        simp
      exact ⟨hmem', hinv, hsign⟩
    have hsum_neg : ∑ p ∈ Bad, ((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) =
        ∑ p ∈ Bad, -((Equiv.Perm.sign p.1 : ℤˣ) : ℤ) := by
      refine Finset.sum_bij (fun p _ => Φ p)
        (fun p hp => (hΦ_props p hp).1)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have := congrArg Φ heq
          rwa [(hΦ_props p₁ hp₁).2.1, (hΦ_props p₂ hp₂).2.1] at this)
        (fun q hq => ⟨Φ q, (hΦ_props q hq).1, (hΦ_props q hq).2.1⟩)
        (fun p hp => by linarith [(hΦ_props p hp).2.2])
    rw [Finset.sum_neg_distrib] at hsum_neg
    linarith
  rw [hgood, hbad, add_zero]

/-- Exact hook-length formula for `ballotSet d u`. -/
private theorem ballotSet_card_mul_z (d u : ℕ) (hd : 1 ≤ d) :
    (ballotSet d u).card * (∏ j ∈ Finset.range d, Nat.factorial (u + j)) =
      Nat.factorial (d * u) * ∏ j ∈ Finset.range d, Nat.factorial j := by
  suffices hz : ((ballotSet d u).card : ℤ) * (∏ j ∈ Finset.range d, (Nat.factorial (u + j) : ℤ)) =
      (Nat.factorial (d * u) : ℤ) * ∏ j ∈ Finset.range d, (Nat.factorial j : ℤ) by
    exact_mod_cast hz
  rw [← signed_walks_eq_ballot d u hd, Finset.sum_mul]
  have hrew :
      ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((walksTo d u σ).card : ℤ) *
            (∏ j ∈ Finset.range d, (Nat.factorial (u + j) : ℤ)) =
        (Nat.factorial (d * u) : ℤ) *
          ∑ σ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
              ∏ a : Fin d, (descPochhammer ℤ (σ a).val).eval ((u + a.val : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_assoc, card_walksTo_mul_z d u hd σ]
    ring
  rw [hrew]
  congr 1
  have hdet :
      ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
            ∏ a : Fin d, (descPochhammer ℤ (σ a).val).eval ((u + a.val : ℕ) : ℤ) =
        (Matrix.of fun (a j : Fin d) =>
          (descPochhammer ℤ j.val).eval ((u + a.val : ℕ) : ℤ)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.transpose_apply]
  rw [hdet]
  have hvand := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (v := fun a : Fin d => ((u + a.val : ℕ) : ℤ))
    (p := fun j : Fin d => descPochhammer ℤ j.val)
    (fun j => descPochhammer_natDegree ℤ j.val)
    (fun j => monic_descPochhammer ℤ j.val)
  rw [← hvand]
  have hshift : (fun a : Fin d => ((u + a.val : ℕ) : ℤ)) =
      fun a : Fin d => (a.val : ℤ) + (u : ℤ) := by
    funext a; push_cast; ring
  rw [hshift, Matrix.det_vandermonde_add]
  cases d with
  | zero => omega
  | succ d' =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial (R := ℤ) d']
    have hsf : (Nat.superFactorial d' : ℤ) = ∏ j ∈ Finset.range (d' + 1), (Nat.factorial j : ℤ) := by
      clear hdet hvand hshift hrew hd
      induction d' with
      | zero => simp [Nat.superFactorial]
      | succ k ih =>
        rw [Nat.superFactorial, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    exact hsf

/-! ### Part C: 2nd Compound Matrix `C2 A`, Levi-Civita tensors, and Ballot Invariants -/

private abbrev PairIdx (b : ℕ) := {p : Fin b × Fin b // p.1 < p.2}

private theorem card_pairIdx (b : ℕ) : Fintype.card (PairIdx b) = Nat.choose b 2 := by
  have hcard : ((Finset.univ : Finset (Fin b)).powersetCard 2).card = Nat.choose b 2 := by
    simp
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_bij (fun p _ => ({p.val.1, p.val.2} : Finset (Fin b))) ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩
  · intro p₁ _ p₂ _ heq
    apply Subtype.ext
    have h1 : p₁.val.1 ∈ ({p₂.val.1, p₂.val.2} : Finset (Fin b)) := by rw [← heq]; simp
    have h2 : p₁.val.2 ∈ ({p₂.val.1, p₂.val.2} : Finset (Fin b)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hlt1 := p₁.2
    have hlt2 := p₂.2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · rw [h1a, h2a] at hlt1; exact absurd hlt1 (lt_irrefl _)
    · exact Prod.ext h1a h2b
    · rw [h1b, h2a] at hlt1; exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
    · rw [h1b, h2b] at hlt1; exact absurd hlt1 (lt_irrefl _)
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨⟨(x, y), hlt⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨(y, x), hgt⟩, Finset.mem_univ _, Finset.pair_comm y x⟩

private def pairVal {R : Type*} [Ring R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (k : Fin d) (p : Fin b × Fin b) : R :=
  if p = (ePair k).val then 1
  else if p = (ePair k).val.swap then -1
  else 0

private theorem pairVal_swap {R : Type*} [Ring R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (k : Fin d) (p : Fin b × Fin b) :
    pairVal (R := R) ePair k p.swap = - pairVal (R := R) ePair k p := by
  dsimp only [pairVal]
  have hne : (ePair k).val ≠ (ePair k).val.swap := by
    intro h
    have h1 := congrArg Prod.fst h
    exact ne_of_lt (ePair k).2 h1
  by_cases h1 : p = (ePair k).val
  · subst h1
    simp [hne.symm]
  · by_cases h2 : p = (ePair k).val.swap
    · subst h2
      simp [Prod.swap_swap, hne.symm]
    · have h1' : p.swap ≠ (ePair k).val := fun h => h2 (by rw [← Prod.swap_swap p, h])
      have h2' : p.swap ≠ (ePair k).val.swap := fun h => h1 (by rw [← Prod.swap_swap p, h, Prod.swap_swap])
      simp [h1, h2, h1', h2']

private theorem pairVal_sorted {R : Type*} [Ring R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (k l : Fin d) :
    pairVal (R := R) ePair k (ePair l).val = if k = l then 1 else 0 := by
  dsimp only [pairVal]
  by_cases hkl : k = l
  · subst hkl; simp [pairVal]
  · have h1 : (ePair l).val ≠ (ePair k).val := fun h => hkl (ePair.injective (Subtype.ext h)).symm
    have h2 : (ePair l).val ≠ (ePair k).val.swap := by
      intro h
      have hl := (ePair l).2
      have hk := (ePair k).2
      have hf := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      dsimp only [Prod.fst_swap, Prod.snd_swap] at hf hs
      rw [hf, hs] at hl
      exact lt_asymm hl hk
    simp [hkl, h1, h2]

private def C2 {R : Type*} [CommRing R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (A : Matrix (Fin b) (Fin b) R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun k l =>
    A (ePair k).val.1 (ePair l).val.1 * A (ePair k).val.2 (ePair l).val.2 -
    A (ePair k).val.1 (ePair l).val.2 * A (ePair k).val.2 (ePair l).val.1

private theorem C2_one {R : Type*} [CommRing R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b) :
    C2 ePair (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  ext k l
  simp only [C2, Matrix.of_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    have hne : (ePair k).val.1 ≠ (ePair k).val.2 := ne_of_lt (ePair k).2
    simp [hne]
  · have hne : (ePair k).val ≠ (ePair l).val := fun h => hkl (ePair.injective (Subtype.ext h))
    have hne_swap : (ePair k).val ≠ (ePair l).val.swap := by
      intro h
      have hk := (ePair k).2
      have hl := (ePair l).2
      have hf := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      dsimp only [Prod.fst_swap, Prod.snd_swap] at hf hs
      rw [hf, hs] at hk
      exact lt_asymm hk hl
    have h1 : ¬ ((ePair k).val.1 = (ePair l).val.1 ∧ (ePair k).val.2 = (ePair l).val.2) :=
      fun ⟨a, c⟩ => hne (Prod.ext a c)
    have h2 : ¬ ((ePair k).val.1 = (ePair l).val.2 ∧ (ePair k).val.2 = (ePair l).val.1) :=
      fun ⟨a, c⟩ => hne_swap (Prod.ext a c)
    simp only [if_neg hkl]
    by_cases ha : (ePair k).val.1 = (ePair l).val.1 <;>
    by_cases hc : (ePair k).val.2 = (ePair l).val.2 <;>
    by_cases had : (ePair k).val.1 = (ePair l).val.2 <;>
    by_cases hcb : (ePair k).val.2 = (ePair l).val.1 <;>
    simp_all

private theorem C2_mul {R : Type*} [CommRing R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (A B : Matrix (Fin b) (Fin b) R) :
    C2 ePair (A * B) = C2 ePair A * C2 ePair B := by
  ext k m
  simp only [C2, Matrix.mul_apply, Matrix.of_apply]
  set xk := (ePair k).val.1
  set yk := (ePair k).val.2
  set xm := (ePair m).val.1
  set ym := (ePair m).val.2
  -- Expand LHS into sum over (a, c) : Fin b × Fin b
  have hlhs :
      (∑ a : Fin b, A xk a * B a xm) * (∑ c : Fin b, A yk c * B c ym) -
      (∑ a : Fin b, A xk a * B a ym) * (∑ c : Fin b, A yk c * B c xm) =
      ∑ q : Fin b × Fin b, (A xk q.1 * A yk q.2) * (B q.1 xm * B q.2 ym - B q.1 ym * B q.2 xm) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hlhs]
  -- Partition Fin b × Fin b into q.1 < q.2, q.2 < q.1, q.1 = q.2
  let Slt := Finset.univ.filter (fun q : Fin b × Fin b => q.1 < q.2)
  let Sgt := Finset.univ.filter (fun q : Fin b × Fin b => q.2 < q.1)
  let Seq := Finset.univ.filter (fun q : Fin b × Fin b => q.1 = q.2)
  have hpart : (Finset.univ : Finset (Fin b × Fin b)) = Slt ∪ (Sgt ∪ Seq) := by
    ext q
    simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint Slt (Sgt ∪ Seq) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with h2 | h2
    · exact lt_asymm h1 h2
    · exact ne_of_lt h1 h2
  have hd2 : Disjoint Sgt Seq := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Sgt, Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ne_of_gt h1 h2
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hSeq : ∑ q ∈ Seq, (A xk q.1 * A yk q.2) * (B q.1 xm * B q.2 ym - B q.1 ym * B q.2 xm) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have heq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
    rw [heq]
    ring
  have hSlt : ∑ q ∈ Slt, (A xk q.1 * A yk q.2) * (B q.1 xm * B q.2 ym - B q.1 ym * B q.2 xm) =
      ∑ l : Fin d, (A xk (ePair l).val.1 * A yk (ePair l).val.2) *
        (B (ePair l).val.1 xm * B (ePair l).val.2 ym - B (ePair l).val.1 ym * B (ePair l).val.2 xm) := by
    symm
    refine Finset.sum_bij (fun l _ => (ePair l).val) ?_ ?_ ?_ ?_
    · intro l _; simp [Slt, (ePair l).2]
    · intro l₁ _ l₂ _ h; exact ePair.injective (Subtype.ext h)
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      exact ⟨ePair.symm ⟨q, hlt⟩, Finset.mem_univ _, by simp⟩
    · intro l _; rfl
  have hSgt : ∑ q ∈ Sgt, (A xk q.1 * A yk q.2) * (B q.1 xm * B q.2 ym - B q.1 ym * B q.2 xm) =
      ∑ l : Fin d, -(A xk (ePair l).val.2 * A yk (ePair l).val.1) *
        (B (ePair l).val.1 xm * B (ePair l).val.2 ym - B (ePair l).val.1 ym * B (ePair l).val.2 xm) := by
    symm
    refine Finset.sum_bij (fun l _ => (ePair l).val.swap) ?_ ?_ ?_ ?_
    · intro l _; simp [Sgt, (ePair l).2]
    · intro l₁ _ l₂ _ h
      have h' : (ePair l₁).val = (ePair l₂).val := by
        have := congrArg Prod.swap h
        simpa using this
      exact ePair.injective (Subtype.ext h')
    · intro q hq
      have hgt : q.2 < q.1 := (Finset.mem_filter.mp hq).2
      exact ⟨ePair.symm ⟨q.swap, hgt⟩, Finset.mem_univ _, by simp⟩
    · intro l _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
  rw [hSeq, add_zero, hSlt, hSgt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem C2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {b d : ℕ} (ePair : Fin d ≃ PairIdx b) (A : Matrix (Fin b) (Fin b) R) :
    C2 ePair (A.map f) = (C2 ePair A).map f := by
  ext k l
  simp [C2]

private theorem det_C2_eq_one {K : Type*} [Field K] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (A : Matrix (Fin b) (Fin b) K) (hA : A.det = 1) :
    (C2 ePair A).det = 1 := by
  refine Matrix.diagonal_transvection_induction (fun M => (C2 ePair M).det = 1) A ?_ ?_ ?_
  · intro D hD
    rw [hA, Matrix.det_diagonal] at hD
    have hC2D : C2 ePair (Matrix.diagonal D) =
        Matrix.diagonal (fun k : Fin d => D (ePair k).val.1 * D (ePair k).val.2) := by
      ext k l
      simp only [C2, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hkl : k = l
      · subst hkl
        have hne : (ePair k).val.1 ≠ (ePair k).val.2 := ne_of_lt (ePair k).2
        simp [hne]
      · have hne : (ePair k).val ≠ (ePair l).val := fun h => hkl (ePair.injective (Subtype.ext h))
        have hne_swap : (ePair k).val ≠ (ePair l).val.swap := by
          intro h
          have hk := (ePair k).2
          have hl := (ePair l).2
          have hf := congrArg Prod.fst h
          have hs := congrArg Prod.snd h
          dsimp only [Prod.fst_swap, Prod.snd_swap] at hf hs
          rw [hf, hs] at hk
          exact lt_asymm hk hl
        have h1 : ¬ ((ePair k).val.1 = (ePair l).val.1 ∧ (ePair k).val.2 = (ePair l).val.2) :=
          fun ⟨a, c⟩ => hne (Prod.ext a c)
        have h2 : ¬ ((ePair k).val.1 = (ePair l).val.2 ∧ (ePair k).val.2 = (ePair l).val.1) :=
          fun ⟨a, c⟩ => hne_swap (Prod.ext a c)
        simp only [if_neg hkl]
        by_cases ha : (ePair k).val.1 = (ePair l).val.1 <;>
        by_cases hc : (ePair k).val.2 = (ePair l).val.2 <;>
        by_cases had : (ePair k).val.1 = (ePair l).val.2 <;>
        by_cases hcb : (ePair k).val.2 = (ePair l).val.1 <;>
        simp_all
    rw [hC2D, Matrix.det_diagonal]
    -- Product over pairs (i < j) of D i * D j equals (∏ i, D i)^(b - 1)
    have hprod_eq : ∏ k : Fin d, D (ePair k).val.1 * D (ePair k).val.2 =
        (∏ i : Fin b, D i) ^ (b - 1) := by
      rw [Equiv.prod_comp ePair (fun p : PairIdx b => D p.val.1 * D p.val.2),
          Finset.prod_mul_distrib]
      have hp1 : ∏ p : PairIdx b, D p.val.1 = ∏ i : Fin b, D i ^ (b - 1 - i.val) := by
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (PairIdx b))) (t := (Finset.univ : Finset (Fin b)))
          (g := fun p => p.val.1) (fun _ _ => Finset.mem_univ _) (f := fun p => D p.val.1)
        rw [← hfib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hconst : ∏ p ∈ Finset.univ.filter (fun p : PairIdx b => p.val.1 = i), D p.val.1 =
            ∏ _p ∈ Finset.univ.filter (fun p : PairIdx b => p.val.1 = i), D i :=
          Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        rw [hconst, Finset.prod_const]
        congr 1
        have hcard : (Finset.univ.filter (fun p : PairIdx b => p.val.1 = i)).card =
            (Finset.univ.filter (fun j : Fin b => i < j)).card := by
          refine Finset.card_bij (fun p _ => p.val.2) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, hp.2 ▸ p.2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            exact Subtype.ext (Prod.ext (hp₁.2.trans hp₂.2.symm) heq)
          · intro j hj
            rw [Finset.mem_filter] at hj
            exact ⟨⟨(i, j), hj.2⟩, by simp, rfl⟩
        rw [hcard]
        have hgt : (Finset.univ.filter (fun j : Fin b => i < j)).card = b - 1 - i.val := by
          have hbij : (Finset.univ.filter (fun j : Fin b => i < j)).card =
              (Finset.Ioo i.val b).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_Ioo.mpr ⟨hj.2, j.isLt⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro n hn; rw [Finset.mem_Ioo] at hn
              refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hn.1⟩
          rw [hbij, Nat.card_Ioo]
          omega
        exact hgt
      have hp2 : ∏ p : PairIdx b, D p.val.2 = ∏ i : Fin b, D i ^ i.val := by
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (PairIdx b))) (t := (Finset.univ : Finset (Fin b)))
          (g := fun p => p.val.2) (fun _ _ => Finset.mem_univ _) (f := fun p => D p.val.2)
        rw [← hfib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hconst : ∏ p ∈ Finset.univ.filter (fun p : PairIdx b => p.val.2 = i), D p.val.2 =
            ∏ _p ∈ Finset.univ.filter (fun p : PairIdx b => p.val.2 = i), D i :=
          Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        rw [hconst, Finset.prod_const]
        congr 1
        have hcard : (Finset.univ.filter (fun p : PairIdx b => p.val.2 = i)).card =
            (Finset.univ.filter (fun j : Fin b => j < i)).card := by
          refine Finset.card_bij (fun p _ => p.val.1) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, hp.2 ▸ p.2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            exact Subtype.ext (Prod.ext heq (hp₁.2.trans hp₂.2.symm))
          · intro j hj
            rw [Finset.mem_filter] at hj
            exact ⟨⟨(j, i), hj.2⟩, by simp, rfl⟩
        rw [hcard]
        have hlt : (Finset.univ.filter (fun j : Fin b => j < i)).card = i.val := by
          have hbij : (Finset.univ.filter (fun j : Fin b => j < i)).card = (Finset.range i.val).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr hj.2
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro n hn; rw [Finset.mem_range] at hn
              refine ⟨⟨n, lt_trans hn i.isLt⟩, ?_, rfl⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hn⟩
          rw [hbij, Finset.card_range]
        exact hlt
      rw [hp1, hp2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add]
      congr 1
      have hi := i.isLt
      omega
    rw [hprod_eq, hD, one_pow]
  · intro t
    let P : Matrix (Fin b) (Fin b) (Polynomial K) :=
      Matrix.transvection t.i t.j Polynomial.X
    let Q : Matrix (Fin b) (Fin b) (Polynomial K) :=
      Matrix.transvection t.i t.j (-Polynomial.X)
    have hPQ : P * Q = 1 := by
      dsimp only [P, Q]
      rw [Matrix.transvection_mul_transvection_same _ _ t.hij, add_neg_cancel, Matrix.transvection_zero]
    have hunit : IsUnit (C2 ePair P).det := by
      refine isUnit_iff_exists_inv.mpr ⟨(C2 ePair Q).det, ?_⟩
      rw [← Matrix.det_mul, ← C2_mul, hPQ, C2_one, Matrix.det_one]
    have hdeg0 : (C2 ePair P).det.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hconst : (C2 ePair P).det = Polynomial.C ((C2 ePair P).det.eval 0) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp
    have heval (x : K) : ((C2 ePair P).det).eval x =
        (C2 ePair (Matrix.transvection t.i t.j x)).det := by
      have h1 := RingHom.map_det (Polynomial.evalRingHom x) (C2 ePair P)
      change ((C2 ePair P).det).eval x = ((C2 ePair P).map (Polynomial.evalRingHom x)).det at h1
      rw [h1, ← C2_map]
      congr 2
      ext r c
      simp [P, Matrix.transvection, Matrix.single, Matrix.one_apply]
      split_ifs <;> simp
    have heval0 : ((C2 ePair P).det).eval 0 = 1 := by
      rw [heval 0, Matrix.transvection_zero, C2_one, Matrix.det_one]
    have htc : ((C2 ePair P).det).eval t.c = 1 := by
      rw [hconst, heval0, Polynomial.eval_C]
    simpa [Matrix.TransvectionStruct.toMatrix, heval t.c] using htc
  · intro A B hA hB
    rw [C2_mul, Matrix.det_mul, hA, hB, mul_one]

private theorem pair_intertwine {R : Type*} [CommRing R] {b d : ℕ} (ePair : Fin d ≃ PairIdx b)
    (A : Matrix (Fin b) (Fin b) R) (p : Fin b × Fin b) (l : Fin d) :
    ∑ q : Fin b × Fin b, (A p.1 q.1 * A p.2 q.2) * pairVal (R := R) ePair l q =
      ∑ k : Fin d, C2 ePair A k l * pairVal (R := R) ePair k p := by
  have hlhs : ∑ q : Fin b × Fin b, (A p.1 q.1 * A p.2 q.2) * pairVal (R := R) ePair l q =
      A p.1 (ePair l).val.1 * A p.2 (ePair l).val.2 -
      A p.1 (ePair l).val.2 * A p.2 (ePair l).val.1 := by
    have hne : (ePair l).val ≠ (ePair l).val.swap := fun h =>
      ne_of_lt (ePair l).2 (congrArg Prod.fst h)
    have hsupp : ∀ q : Fin b × Fin b, q ∉ ({(ePair l).val, (ePair l).val.swap} : Finset (Fin b × Fin b)) →
        (A p.1 q.1 * A p.2 q.2) * pairVal (R := R) ePair l q = 0 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [pairVal, hq.1, hq.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hsupp q hq),
        Finset.sum_pair hne]
    simp only [pairVal, if_pos rfl, if_neg hne.symm, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [hlhs]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · let k0 : Fin d := ePair.symm ⟨p, hlt⟩
    have honly : ∀ k : Fin d, k ≠ k0 → C2 ePair A k l * pairVal (R := R) ePair k p = 0 := by
      intro k hk
      have hp : p = (ePair k0).val := by simp [k0]
      rw [hp, pairVal_sorted, if_neg hk, mul_zero]
    rw [Finset.sum_eq_single k0 (fun k _ hk => honly k hk) (fun h => absurd (Finset.mem_univ _) h)]
    have hp : p = (ePair k0).val := by simp [k0]
    rw [hp, pairVal_sorted, if_pos rfl, mul_one]
    simp [C2]
  · have hzero : A p.1 (ePair l).val.1 * A p.2 (ePair l).val.2 -
        A p.1 (ePair l).val.2 * A p.2 (ePair l).val.1 = 0 := by rw [heq]; ring
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : p ≠ (ePair k).val := fun h => ne_of_lt (ePair k).2 (h ▸ heq)
    have h2 : p ≠ (ePair k).val.swap := fun h =>
      ne_of_lt (ePair k).2 (by
        have hf := congrArg Prod.fst h
        have hs := congrArg Prod.snd h
        dsimp only [Prod.fst_swap, Prod.snd_swap] at hf hs
        rw [← hf, ← hs, heq])
    simp [pairVal, h1, h2]
  · let k0 : Fin d := ePair.symm ⟨p.swap, hgt⟩
    have hp : p.swap = (ePair k0).val := by simp [k0]
    have hval_k (k : Fin d) : pairVal (R := R) ePair k p = -(if k = k0 then (1 : R) else 0) := by
      have h1 := pairVal_swap (R := R) ePair k p.swap
      rw [Prod.swap_swap, hp, pairVal_sorted] at h1
      exact h1
    have honly : ∀ k : Fin d, k ≠ k0 → C2 ePair A k l * pairVal (R := R) ePair k p = 0 := by
      intro k hk
      rw [hval_k k, if_neg hk, neg_zero, mul_zero]
    rw [Finset.sum_eq_single k0 (fun k _ hk => honly k hk) (fun h => absurd (Finset.mem_univ _) h)]
    rw [hval_k k0, if_pos rfl, mul_neg, mul_one]
    have h1 : (ePair k0).val.1 = p.2 := by rw [← hp]; rfl
    have h2 : (ePair k0).val.2 = p.1 := by rw [← hp]; rfl
    simp only [C2, Matrix.of_apply, h1, h2]
    ring

private def leviCivita {R : Type*} [CommRing R] (m : ℕ) (v : Fin m → Fin m) : R :=
  ∑ σ : Equiv.Perm (Fin m), if (∀ i, σ i = v i) then ((Equiv.Perm.sign σ : ℤˣ) : R) else 0

private theorem leviCivita_id {R : Type*} [CommRing R] (m : ℕ) :
    leviCivita (R := R) m id = 1 := by
  dsimp only [leviCivita]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ
    have hnot : ¬ (∀ i, σ i = id i) := fun h => hσ (Equiv.ext h)
    rw [if_neg hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem leviCivita_act {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (w : Fin m → Fin m) :
    ∑ z : Fin m → Fin m, (∏ i : Fin m, A (w i) (z i)) * leviCivita (R := R) m z =
      A.det * leviCivita (R := R) m w := by
  have hlhs :
      ∑ z : Fin m → Fin m, (∏ i : Fin m, A (w i) (z i)) * leviCivita (R := R) m z =
        (A.submatrix w id).det := by
    simp only [leviCivita, Finset.mul_sum]
    rw [Finset.sum_comm, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (fun i => σ i)]
    · simp only [forall_true_iff, ↓reduceIte, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Units.smul_def, zsmul_eq_mul, mul_comm]
    · intro z _ hz
      have hnot : ¬ (∀ i, σ i = z i) := fun h => hz (funext fun i => (h i).symm)
      rw [if_neg hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  by_cases hinj : Function.Injective w
  · have hbij : Function.Bijective w := (Finite.injective_iff_bijective).mp hinj
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective w hbij
    have hdet : (A.submatrix w id).det = ((Equiv.Perm.sign τ : ℤˣ) : R) * A.det := by
      have h1 := Matrix.det_permute τ A
      simpa [τ, Units.smul_def, zsmul_eq_mul] using h1
    have hlc : leviCivita (R := R) m w = ((Equiv.Perm.sign τ : ℤˣ) : R) := by
      dsimp only [leviCivita]
      rw [Finset.sum_eq_single τ]
      · simp [τ]
      · intro σ _ hσ
        have hnot : ¬ (∀ i, σ i = w i) := fun h => hσ (Equiv.ext h)
        rw [if_neg hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdet, hlc, mul_comm]
  · have hex : ∃ i j : Fin m, i ≠ j ∧ w i = w j := by
      by_contra h
      apply hinj
      intro i j hij
      by_contra hne
      exact h ⟨i, j, hne, hij⟩
    rcases hex with ⟨i, j, hij, hwij⟩
    have hdet0 : (A.submatrix w id).det = 0 :=
      Matrix.det_zero_of_row_eq hij (funext fun c => by simp [hwij])
    have hlc0 : leviCivita (R := R) m w = 0 := by
      dsimp only [leviCivita]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hnot : ¬ (∀ k, σ k = w k) := fun h =>
        hij (σ.injective (by rw [h i, h j, hwij]))
      rw [if_neg hnot]
    rw [hdet0, hlc0, mul_zero]

/-- Product of `u` determinant tensors along a partition `e : Fin u × Fin d ≃ Fin r`. -/
private def blockDet {R : Type*} [CommRing R] {r d u : ℕ} (e : Fin u × Fin d ≃ Fin r)
    (v : Fin r → Fin d) : R :=
  ∏ c : Fin u, leviCivita (R := R) d (fun a : Fin d => v (e (c, a)))

private theorem blockDet_act {R : Type*} [CommRing R] {r d u : ℕ} (e : Fin u × Fin d ≃ Fin r)
    (A : Matrix (Fin d) (Fin d) R) (w : Fin r → Fin d) :
    ∑ z : Fin r → Fin d, (∏ s : Fin r, A (w s) (z s)) * blockDet (R := R) e z =
      A.det ^ u * blockDet (R := R) e w := by
  let reidx : (Fin r → Fin d) ≃ (Fin u → (Fin d → Fin d)) :=
    (Equiv.arrowCongr e.symm (Equiv.refl (Fin d))).trans (Equiv.curry (Fin u) (Fin d) (Fin d))
  have hlhs :
      ∑ z : Fin r → Fin d, (∏ s : Fin r, A (w s) (z s)) * blockDet (R := R) e z =
        ∑ Z : Fin u → (Fin d → Fin d),
          ∏ c : Fin u, ((∏ a : Fin d, A (w (e (c, a))) (Z c a)) * leviCivita (R := R) d (Z c)) := by
    rw [← Equiv.sum_comp reidx.symm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    have hprod1 : ∏ s : Fin r, A (w s) (reidx.symm Z s) =
        ∏ c : Fin u, ∏ a : Fin d, A (w (e (c, a))) (Z c a) := by
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun a _ => ?_
      simp [reidx]
    have hprod2 : blockDet (R := R) e (reidx.symm Z) =
        ∏ c : Fin u, leviCivita (R := R) d (Z c) := by
      dsimp only [blockDet]
      refine Finset.prod_congr rfl fun c _ => ?_
      congr 1
      funext a
      simp [reidx]
    rw [hprod1, hprod2, Finset.prod_mul_distrib]
  rw [hlhs, ← Fintype.prod_sum
    (fun (c : Fin u) (y : Fin d → Fin d) => (∏ a : Fin d, A (w (e (c, a))) (y a)) * leviCivita (R := R) d y)]
  have heach (c : Fin u) :
      ∑ y : Fin d → Fin d, (∏ a : Fin d, A (w (e (c, a))) (y a)) * leviCivita (R := R) d y =
        A.det * leviCivita (R := R) d (fun a : Fin d => w (e (c, a))) :=
    leviCivita_act A (fun a : Fin d => w (e (c, a)))
  simp_rw [heach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Canonical column-row equivalence `Fin u × Fin d ≃ Fin (d * u)` for a ballot word `w`. -/
private noncomputable def ballotEquiv {d u : ℕ} (w : Fin (d * u) → Fin d)
    (hw : w ∈ ballotSet d u) : Fin u × Fin d ≃ Fin (d * u) := by
  classical
  have hcnt : ∀ a : Fin d, (Finset.univ.filter (fun s : Fin (d * u) => w s = a)).card = u :=
    (Finset.mem_filter.mp hw).2.1
  let f : Fin u × Fin d → Fin (d * u) := fun p =>
    ((Finset.univ.filter (fun s : Fin (d * u) => w s = p.2)).orderEmbOfFin (hcnt p.2)) p.1
  have hwf : ∀ p : Fin u × Fin d, w (f p) = p.2 := fun p => by
    have hmem := Finset.orderEmbOfFin_mem (Finset.univ.filter (fun s : Fin (d * u) => w s = p.2))
      (hcnt p.2) p.1
    exact (Finset.mem_filter.mp hmem).2
  have hinj : Function.Injective f := by
    intro p₁ p₂ heq
    have h2 : p₁.2 = p₂.2 := by rw [← hwf p₁, ← hwf p₂, heq]
    rcases p₁ with ⟨c₁, a₁⟩
    rcases p₂ with ⟨c₂, a₂⟩
    dsimp only at h2
    subst h2
    have h1 : c₁ = c₂ := ((Finset.univ.filter (fun s : Fin (d * u) => w s = a₁)).orderEmbOfFin
      (hcnt a₁)).injective heq
    rw [h1]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [mul_comm]⟩
  exact Equiv.ofBijective f hbij

private theorem ballotEquiv_apply_word {d u : ℕ} (w : Fin (d * u) → Fin d)
    (hw : w ∈ ballotSet d u) (c : Fin u) (a : Fin d) :
    w (ballotEquiv w hw (c, a)) = a := by
  classical
  have hcnt : ∀ x : Fin d, (Finset.univ.filter (fun s : Fin (d * u) => w s = x)).card = u :=
    (Finset.mem_filter.mp hw).2.1
  have hmem := Finset.orderEmbOfFin_mem (Finset.univ.filter (fun s : Fin (d * u) => w s = a))
    (hcnt a) c
  exact (Finset.mem_filter.mp hmem).2

private theorem ballotEquiv_strictMono_row {d u : ℕ} (w : Fin (d * u) → Fin d)
    (hw : w ∈ ballotSet d u) (c : Fin u) {a b : Fin d} (hab : a < b) :
    ballotEquiv w hw (c, a) < ballotEquiv w hw (c, b) := by
  classical
  have hcnt : ∀ x : Fin d, (Finset.univ.filter (fun s : Fin (d * u) => w s = x)).card = u :=
    (Finset.mem_filter.mp hw).2.1
  have hbal := (Finset.mem_filter.mp hw).2.2
  let t : Fin (d * u) := ballotEquiv w hw (c, b)
  let embB := (Finset.univ.filter (fun s : Fin (d * u) => w s = b)).orderEmbOfFin (hcnt b)
  let embA := (Finset.univ.filter (fun s : Fin (d * u) => w s = a)).orderEmbOfFin (hcnt a)
  -- At time t.val + 1, countUpTo w (t.val + 1) b = c.val + 1
  have hcntB : countUpTo w (t.val + 1) b = c.val + 1 := by
    have hbij : (Finset.univ.filter (fun s : Fin (d * u) => s.val < t.val + 1 ∧ w s = b)).card =
        (Finset.univ.filter (fun k : Fin u => k ≤ c)).card := by
      symm
      refine Finset.card_bij (fun k _ => embB k) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        have hle : embB k ≤ embB c := embB.monotone hk.2
        have hmem := Finset.orderEmbOfFin_mem _ (hcnt b) k
        exact ⟨Finset.mem_univ _, Nat.lt_succ_of_le hle, (Finset.mem_filter.mp hmem).2⟩
      · intro k₁ _ k₂ _ heq; exact embB.injective heq
      · intro s hs
        rw [Finset.mem_filter] at hs
        have hmem : s ∈ Finset.univ.filter (fun s : Fin (d * u) => w s = b) := by
          simp [hs.2.2]
        have hrange := Finset.range_orderEmbOfFin (Finset.univ.filter (fun s : Fin (d * u) => w s = b))
          (hcnt b)
        have hs_mem : s ∈ Set.range embB := by rw [hrange]; exact hmem
        rcases hs_mem with ⟨k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle : embB k ≤ embB c := Nat.le_of_lt_succ hs.2.1
        exact embB.le_iff_le.mp hle
    rw [countUpTo, hbij]
    have hc_card : (Finset.univ.filter (fun k : Fin u => k ≤ c)).card = c.val + 1 := by
      have h1 : (Finset.univ.filter (fun k : Fin u => k ≤ c)).card = (Finset.range (c.val + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro n hn; rw [Finset.mem_range] at hn
          refine ⟨⟨n, lt_of_lt_of_le hn c.isLt⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ hn⟩
      rw [h1, Finset.card_range]
    exact hc_card
  have hcnt_anti : ∀ {x y : Fin d}, x ≤ y → countUpTo w (t.val + 1) y ≤ countUpTo w (t.val + 1) x := by
    intro x y hxy
    have hstep : ∀ k : ℕ, ∀ (hk : x.val + k < d),
        countUpTo w (t.val + 1) ⟨x.val + k, hk⟩ ≤ countUpTo w (t.val + 1) x := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt_prev : x.val + k < d := by omega
        have hprev := ih hlt_prev
        have hadj : (⟨x.val + k, hlt_prev⟩ : Fin d) < ⟨x.val + (k + 1), hk⟩ := by
          show x.val + k < x.val + (k + 1); omega
        have hpos := hbal ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ ⟨x.val + k, hlt_prev⟩ ⟨x.val + (k + 1), hk⟩ hadj
        simp only [walkPos] at hpos
        omega
    have hdiff : x.val + (y.val - x.val) = y.val := Nat.add_sub_of_le hxy
    have hy_eq : (⟨x.val + (y.val - x.val), by omega⟩ : Fin d) = y := Fin.ext hdiff
    have := hstep (y.val - x.val) (by omega)
    rwa [hy_eq] at this
  have hcntA_ge : c.val + 1 ≤ countUpTo w (t.val + 1) a := by
    rw [← hcntB]
    exact hcnt_anti (le_of_lt hab)
  -- Hence embA c ≤ t; since w (embA c) = a ≠ b = w t, strict inequality embA c < t
  by_contra hnot
  have hgt : t ≤ embA c := le_of_not_gt hnot
  have hsub : Finset.univ.filter (fun s : Fin (d * u) => s.val < t.val + 1 ∧ w s = a) ⊆
      (Finset.univ.filter (fun k : Fin u => k < c)).image embA := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hmem : s ∈ Finset.univ.filter (fun s : Fin (d * u) => w s = a) := by simp [hs.2.2]
    have hrange := Finset.range_orderEmbOfFin (Finset.univ.filter (fun s : Fin (d * u) => w s = a))
      (hcnt a)
    have hs_mem : s ∈ Set.range embA := by rw [hrange]; exact hmem
    rcases hs_mem with ⟨k, rfl⟩
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hne : embA k ≠ t := fun h => by
      have hw1 : w (embA k) = a := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hcnt a) k)).2
      have hw2 : w t = b := ballotEquiv_apply_word w hw c b
      rw [h, hw2] at hw1
      exact ne_of_lt hab hw1.symm
    have hlt : embA k < embA c := lt_of_lt_of_le (lt_of_le_of_ne (Nat.le_of_lt_succ hs.2.1) hne) hgt
    exact embA.lt_iff_lt.mp hlt
  have hcard_lt : countUpTo w (t.val + 1) a ≤ c.val := by
    calc countUpTo w (t.val + 1) a
        ≤ ((Finset.univ.filter (fun k : Fin u => k < c)).image embA).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun k : Fin u => k < c)).card := Finset.card_image_le
      _ = c.val := by
          have h1 : (Finset.univ.filter (fun k : Fin u => k < c)).card = (Finset.range c.val).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr hk.2
            · intro k₁ _ k₂ _ h; exact Fin.ext h
            · intro n hn; rw [Finset.mem_range] at hn
              refine ⟨⟨n, lt_trans hn c.isLt⟩, ?_, rfl⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hn⟩
          rw [h1, Finset.card_range]
  omega

/-- Ballot determinant tensors have lex-smallest word `w` with coefficient `1`,
    hence are linearly independent! -/
private theorem ballot_blockDet_linearIndependent {K : Type*} [Field K] (d u : ℕ) :
    LinearIndependent K (fun p : ↥(ballotSet d u) =>
      blockDet (R := K) (ballotEquiv p.val p.2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  by_contra hne
  have hne' : ∃ p : ↥(ballotSet d u), coeff p ≠ 0 := by
    by_contra h; exact hne (fun p => by by_contra hp; exact h ⟨p, hp⟩)
  let supp : Finset (↥(ballotSet d u)) := Finset.univ.filter (fun p => coeff p ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    rcases hne' with ⟨p, hp⟩; exact ⟨p, by simp [supp, hp]⟩
  let toLex (w : Fin (d * u) → Fin d) : List (Fin d) := List.ofFn w
  have htoLex_inj : Function.Injective toLex := List.ofFn_injective
  let Slist := supp.image (fun p => toLex p.val)
  have hSlist_ne : Slist.Nonempty := hsupp_ne.image _
  let wmin_list := Slist.min' hSlist_ne
  have hwmin_mem : wmin_list ∈ Slist := Finset.min'_mem Slist hSlist_ne
  rcases Finset.mem_image.mp hwmin_mem with ⟨p0, hp0, hp0_eq⟩
  have heval := congrFun hsum p0.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hp0_val : blockDet (R := K) (ballotEquiv p0.val p0.2) p0.val = 1 := by
    dsimp only [blockDet]
    refine Finset.prod_eq_one fun c _ => ?_
    have hid : (fun a : Fin d => p0.val (ballotEquiv p0.val p0.2 (c, a))) = id := by
      funext a; exact ballotEquiv_apply_word p0.val p0.2 c a
    rw [hid]
    exact leviCivita_id d
  have hother (p : ↥(ballotSet d u)) (hp : p ≠ p0) :
      coeff p * blockDet (R := K) (ballotEquiv p.val p.2) p0.val = 0 := by
    by_cases hc : coeff p = 0
    · rw [hc, zero_mul]
    · suffices hbd0 : blockDet (R := K) (ballotEquiv p.val p.2) p0.val = 0 by rw [hbd0, mul_zero]
      have hp_supp : p ∈ supp := by simp [supp, hc]
      have hle : toLex p0.val ≤ toLex p.val := by
        rw [hp0_eq]
        exact Finset.min'_le Slist _ (Finset.mem_image_of_mem _ hp_supp)
      have hne_val : p0.val ≠ p.val := fun h => hp (Subtype.ext h.symm)
      have hlt : toLex p0.val < toLex p.val := lt_of_le_of_ne hle (fun h => hne_val (htoLex_inj h))
      have hex_diff : ∃ s : Fin (d * u), p0.val s ≠ p.val s := by
        by_contra h; exact hne_val (funext fun s => by by_contra hs; exact h ⟨s, hs⟩)
      have hex_nat : ∃ n : ℕ, ∃ hn : n < d * u, p0.val ⟨n, hn⟩ ≠ p.val ⟨n, hn⟩ := by
        rcases hex_diff with ⟨s, hs⟩; exact ⟨s.val, s.isLt, hs⟩
      let n0 := Nat.find hex_nat
      have hn0_spec := Nat.find_spec hex_nat
      rcases hn0_spec with ⟨hn0_lt, hn0_ne⟩
      let s0 : Fin (d * u) := ⟨n0, hn0_lt⟩
      have hagree : ∀ s : Fin (d * u), s < s0 → p0.val s = p.val s := by
        intro s hs
        by_contra hne_s
        exact Nat.find_min hex_nat hs ⟨s.isLt, hne_s⟩
      have hlt_s0 : p0.val s0 < p.val s0 := by
        by_contra hge
        have hgt : p.val s0 < p0.val s0 := lt_of_le_of_ne (le_of_not_gt hge) hn0_ne.symm
        have hrev : List.ofFn p.val < List.ofFn p0.val := by
          have haux : ∀ (m : ℕ) (f g : Fin m → Fin d) (k : Fin m),
              (∀ j : Fin m, j < k → f j = g j) → f k < g k →
              List.ofFn f < List.ofFn g := by
            intro m
            induction m with
            | zero => intro _ _ k; exact Fin.elim0 k
            | succ m ihm =>
              intro f g k
              refine Fin.cases ?_ ?_ k
              · intro _ hfk
                rw [List.ofFn_succ, List.ofFn_succ]
                exact List.Lex.rel hfk
              · intro k' hag hfk
                rw [List.ofFn_succ, List.ofFn_succ]
                have h0 : f 0 = g 0 := hag 0 (Fin.succ_pos k')
                rw [h0]
                exact List.Lex.cons (ihm (fun j => f j.succ) (fun j => g j.succ) k'
                  (fun j hj => hag j.succ (Fin.succ_lt_succ_iff.mpr hj)) hfk)
          exact haux (d * u) p.val p0.val s0 (fun s hs => (hagree s hs).symm) hgt
        exact lt_asymm hlt hrev
      let ca := (ballotEquiv p.val p.2).symm s0
      let c0 := ca.1
      let a0 := ca.2
      have hca : ballotEquiv p.val p.2 (c0, a0) = s0 := Equiv.apply_symm_apply _ s0
      have hpa0 : p.val s0 = a0 := by rw [← hca]; exact ballotEquiv_apply_word p.val p.2 c0 a0
      let b0 : Fin d := p0.val s0
      have hb0_lt : b0 < a0 := hpa0 ▸ hlt_s0
      let s1 : Fin (d * u) := ballotEquiv p.val p.2 (c0, b0)
      have hs1_lt : s1 < s0 := by
        rw [← hca]
        exact ballotEquiv_strictMono_row p.val p.2 c0 hb0_lt
      have hp0_s1 : p0.val s1 = b0 := by
        rw [hagree s1 hs1_lt]
        exact ballotEquiv_apply_word p.val p.2 c0 b0
      have hlc0 : leviCivita (R := K) d (fun a : Fin d => p0.val (ballotEquiv p.val p.2 (c0, a))) = 0 := by
        dsimp only [leviCivita]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hnot : ¬ (∀ a : Fin d, σ a = p0.val (ballotEquiv p.val p.2 (c0, a))) := by
          intro h
          have h1 : σ b0 = b0 := by rw [h b0]; exact hp0_s1
          have h2 : σ a0 = b0 := by rw [h a0, hca]
          exact ne_of_lt hb0_lt (σ.injective (h1.trans h2.symm))
        rw [if_neg hnot]
      dsimp only [blockDet]
      exact Finset.prod_eq_zero (Finset.mem_univ c0) hlc0
  rw [Finset.sum_eq_single p0 (fun p _ hp => hother p hp) (fun h => absurd (Finset.mem_univ _) h),
      hp0_val, mul_one] at heval
  have hp0_ne : coeff p0 ≠ 0 := by
    have := hp0
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  exact hp0_ne heval

end PairedCollisionAux

theorem Conjectures.LanglandsBridges.PairedCollisionInvariantBound : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime],
      let E := AlgebraicClosure (Padic p)
      ∀ (H : Type) [AddCommGroup H] [Module E H] [FiniteDimensional E H]
        (b r l t : ℕ) (τ : Fin r → Module.End E H),
        2 ≤ b → 1 ≤ r →
        (∀ j, Function.Involutive (τ j)) →
        (∀ i j, Function.Commute (τ i) (τ j)) →
        let d := Nat.choose b 2
        let W := (Fin r → Fin b × Fin b) × (Fin l → Fin b)
        let swapPair := fun (j : Fin r) (w : W) =>
          ((fun i => if i = j then (w.1 i).swap else w.1 i), w.2)
        let act := fun (A : Matrix (Fin b) (Fin b) E)
            (f : Fin t → W → E) (h : Fin t) (w : W) =>
          ∑ z : W, ((∏ i : Fin r, A (w.1 i).1 (z.1 i).1 * A (w.1 i).2 (z.1 i).2) *
            (∏ i : Fin l, A (w.2 i) (z.2 i))) * f h z
        let invSpace : Set (Fin t → W → E) :=
          {f | ∀ A : Matrix (Fin b) (Fin b) E, A.det = 1 → act A f = f}
        let containsBlock := fun S : Set (Fin t → W → E) =>
          ∃ e : (Fin t → W → E) →ₗ[E] H, Set.InjOn e S ∧
            ∀ f ∈ S, ∀ j : Fin r, τ j (e f) = e (fun h w => f h (swapPair j w))
        let alt : Submodule E H := ⨅ j : Fin r, LinearMap.ker ((τ j + (1 : Module.End E H)) : H →ₗ[E] H)
        let c := Nat.factorial r * ∏ j ∈ Finset.range d, Nat.factorial j
        let z := ∏ j ∈ Finset.range d, Nat.factorial (r / d + j)
        (containsBlock Set.univ → t * d ^ r * b ^ l ≤ Module.finrank E alt) ∧
        (b ∣ l → d ∣ r → containsBlock invSpace →
          t * c ≤ Module.finrank E alt * z ∧
          d ^ r * z ≤ (r + 1) ^ d * (r + d) ^ (d * (d - 1) / 2) * c)) := by
  classical
  intro p _ E H _ _ _ b r l t τ hb hr hτinv hτcomm
  dsimp only
  set d := Nat.choose b 2
  set W := (Fin r → Fin b × Fin b) × (Fin l → Fin b)
  let swapPair : Fin r → W → W := fun j w =>
    ((fun i => if i = j then (w.1 i).swap else w.1 i), w.2)
  let act : Matrix (Fin b) (Fin b) E → (Fin t → W → E) → (Fin t → W → E) :=
    fun A f h w =>
      ∑ z : W, ((∏ i : Fin r, A (w.1 i).1 (z.1 i).1 * A (w.1 i).2 (z.1 i).2) *
        (∏ i : Fin l, A (w.2 i) (z.2 i))) * f h z
  let invSpace : Set (Fin t → W → E) :=
    {f | ∀ A : Matrix (Fin b) (Fin b) E, A.det = 1 → act A f = f}
  let alt : Submodule E H :=
    ⨅ j : Fin r, LinearMap.ker ((τ j + (1 : Module.End E H)) : H →ₗ[E] H)
  have hd_pos : 1 ≤ d := by
    have h2 : Nat.choose 2 2 ≤ Nat.choose b 2 := Nat.choose_le_choose 2 hb
    simpa [d] using h2
  have ePair : Fin d ≃ PairedCollisionAux.PairIdx b :=
    Fintype.equivOfCardEq (by simp [d, PairedCollisionAux.card_pairIdx])
  constructor
  · -- Part 1: Full block lower bound t * d^r * b^l ≤ finrank E alt
    rintro ⟨e, he_inj, he_eq⟩
    let Idx := Fin t × (Fin r → Fin d) × (Fin l → Fin b)
    let basisFn (idx : Idx) : Fin t → W → E := fun h w =>
      if h = idx.1 ∧ w.2 = idx.2.2 then
        ∏ i : Fin r, PairedCollisionAux.pairVal (R := E) ePair (idx.2.1 i) (w.1 i)
      else 0
    have hmem_alt (idx : Idx) : e (basisFn idx) ∈ alt := by
      simp only [alt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.add_apply,
        Module.End.one_apply]
      intro j
      rw [he_eq (basisFn idx) (Set.mem_univ _) j]
      have hneg : (fun h w => basisFn idx h (swapPair j w)) = -(basisFn idx) := by
        funext h w
        simp only [basisFn, swapPair, Pi.neg_apply]
        split_ifs with hc
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ
                (fun i => PairedCollisionAux.pairVal (R := E) ePair (idx.2.1 i) (w.1 i))
                (Finset.mem_univ j)]
          have hrest :
              ∏ i ∈ Finset.univ.erase j,
                PairedCollisionAux.pairVal (R := E) ePair (idx.2.1 i)
                  (if i = j then (w.1 i).swap else w.1 i) =
              ∏ i ∈ Finset.univ.erase j,
                PairedCollisionAux.pairVal (R := E) ePair (idx.2.1 i) (w.1 i) :=
            Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
          rw [hrest, if_pos rfl, PairedCollisionAux.pairVal_swap, neg_mul]
        · simp
      rw [hneg, map_neg, neg_add_cancel]
    let vecs : Idx → ↥alt := fun idx => ⟨e (basisFn idx), hmem_alt idx⟩
    have hli : LinearIndependent E vecs := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum
      have hsumH : e (∑ idx : Idx, coeff idx • basisFn idx) = 0 := by
        rw [map_sum]
        have hval := congrArg Subtype.val hsum
        simpa [vecs] using hval
      have hsumF : ∑ idx : Idx, coeff idx • basisFn idx = 0 := by
        have h0 : e 0 = 0 := map_zero e
        exact he_inj (Set.mem_univ _) (Set.mem_univ _) (hsumH.trans h0.symm)
      intro idx0
      have hev := congrFun (congrFun hsumF idx0.1) (fun i => (ePair (idx0.2.1 i)).val, idx0.2.2)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      have hdiag : basisFn idx0 idx0.1 (fun i => (ePair (idx0.2.1 i)).val, idx0.2.2) = 1 := by
        simp only [basisFn, and_self, ↓reduceIte]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [PairedCollisionAux.pairVal_sorted, if_pos rfl]
      have hoff (idx : Idx) (hne : idx ≠ idx0) :
          coeff idx * basisFn idx idx0.1 (fun i => (ePair (idx0.2.1 i)).val, idx0.2.2) = 0 := by
        by_cases h1 : idx0.1 = idx.1 ∧ idx0.2.2 = idx.2.2
        · have hne_mid : idx.2.1 ≠ idx0.2.1 := fun hm =>
            hne (Prod.ext h1.1.symm (Prod.ext hm h1.2.symm))
          have hex : ∃ i : Fin r, idx.2.1 i ≠ idx0.2.1 i := by
            by_contra h; exact hne_mid (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
          rcases hex with ⟨i0, hi0⟩
          have h0 : basisFn idx idx0.1 (fun i => (ePair (idx0.2.1 i)).val, idx0.2.2) = 0 := by
            simp only [basisFn, h1, and_self, ↓reduceIte]
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            rw [PairedCollisionAux.pairVal_sorted, if_neg hi0]
          rw [h0, mul_zero]
        · simp [basisFn, h1]
      rw [Finset.sum_eq_single idx0 (fun idx _ hne => hoff idx hne)
          (fun h => absurd (Finset.mem_univ _) h), hdiag, mul_one] at hev
      exact hev
    have hcard_le := hli.fintype_card_le_finrank
    have hcard_idx : Fintype.card Idx = t * d ^ r * b ^ l := by
      simp [Idx, mul_assoc]
    rwa [hcard_idx] at hcard_le
  · -- Part 2: Invariant subspace bound + polynomial loss bound
    intro hbl hdr ⟨e, he_inj, he_eq⟩
    refine ⟨?_, PairedCollisionAux.poly_loss_bound d r hd_pos hr hdr⟩
    let u := r / d
    have hdu : d * u = r := Nat.mul_div_cancel' hdr
    let ql := l / b
    have hbql : b * ql = l := Nat.mul_div_cancel' hbl
    -- Identify Fin r ≃ Fin (d * u) and Fin ql × Fin b ≃ Fin l
    let eR : Fin (d * u) ≃ Fin r := finCongr hdu
    let eL : Fin ql × Fin b ≃ Fin l :=
      (finProdFinEquiv).trans (finCongr (by rw [mul_comm, hbql]))
    -- Single-slot determinant tensor D_single on (Fin l → Fin b)
    let Dsingle : (Fin l → Fin b) → E := PairedCollisionAux.blockDet (R := E) eL
    have hDsingle_inv (A : Matrix (Fin b) (Fin b) E) (hA : A.det = 1) (w₂ : Fin l → Fin b) :
        ∑ z₂ : Fin l → Fin b, (∏ i : Fin l, A (w₂ i) (z₂ i)) * Dsingle z₂ = Dsingle w₂ := by
      have h1 := PairedCollisionAux.blockDet_act (R := E) eL A w₂
      rw [hA, one_pow, one_mul] at h1
      exact h1
    let w₂_base : Fin l → Fin b := fun i => (eL.symm i).2
    have hDsingle_base : Dsingle w₂_base = 1 := by
      dsimp only [Dsingle, PairedCollisionAux.blockDet]
      refine Finset.prod_eq_one fun c _ => ?_
      have hid : (fun a : Fin b => w₂_base (eL (c, a))) = id := by
        funext a; simp [w₂_base]
      rw [hid]
      exact PairedCollisionAux.leviCivita_id b
    -- Lifting g : (Fin (d * u) → Fin d) → E to Fin r → Fin b × Fin b
    let liftPair (g : (Fin (d * u) → Fin d) → E) (w₁ : Fin r → Fin b × Fin b) : E :=
      ∑ v : Fin (d * u) → Fin d, g v *
        ∏ s : Fin (d * u), PairedCollisionAux.pairVal (R := E) ePair (v s) (w₁ (eR s))
    have hlift_swap (g : (Fin (d * u) → Fin d) → E) (j : Fin r) (w₁ : Fin r → Fin b × Fin b) :
        liftPair g (fun i => if i = j then (w₁ i).swap else w₁ i) = - liftPair g w₁ := by
      dsimp only [liftPair]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      let s0 : Fin (d * u) := eR.symm j
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
          ← Finset.mul_prod_erase Finset.univ
            (fun s => PairedCollisionAux.pairVal (R := E) ePair (v s) (w₁ (eR s)))
            (Finset.mem_univ s0)]
      have hrest :
          ∏ s ∈ Finset.univ.erase s0,
            PairedCollisionAux.pairVal (R := E) ePair (v s)
              (if eR s = j then (w₁ (eR s)).swap else w₁ (eR s)) =
          ∏ s ∈ Finset.univ.erase s0,
            PairedCollisionAux.pairVal (R := E) ePair (v s) (w₁ (eR s)) :=
        Finset.prod_congr rfl fun s hs => by
          have hne : eR s ≠ j := fun h =>
            Finset.ne_of_mem_erase hs (eR.injective (by simpa [s0] using h))
          rw [if_neg hne]
      have hs0 : eR s0 = j := eR.apply_symm_apply j
      rw [hrest, if_pos hs0, PairedCollisionAux.pairVal_swap]
      ring
    have hlift_eval (g : (Fin (d * u) → Fin d) → E) (v0 : Fin (d * u) → Fin d) :
        liftPair g (fun i => (ePair (v0 (eR.symm i))).val) = g v0 := by
      dsimp only [liftPair]
      rw [Finset.sum_eq_single v0]
      · have h1 : ∏ s : Fin (d * u),
            PairedCollisionAux.pairVal (R := E) ePair (v0 s) (ePair (v0 (eR.symm (eR s)))).val = 1 := by
          refine Finset.prod_eq_one fun s _ => ?_
          rw [Equiv.symm_apply_apply, PairedCollisionAux.pairVal_sorted, if_pos rfl]
        rw [h1, mul_one]
      · intro v _ hne
        have hex : ∃ s : Fin (d * u), v s ≠ v0 s := by
          by_contra h; exact hne (funext fun s => by by_contra hs; exact h ⟨s, hs⟩)
        rcases hex with ⟨s0, hs0⟩
        have h0 : ∏ s : Fin (d * u),
            PairedCollisionAux.pairVal (R := E) ePair (v s) (ePair (v0 (eR.symm (eR s)))).val = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ s0) ?_
          rw [Equiv.symm_apply_apply, PairedCollisionAux.pairVal_sorted, if_neg hs0]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlift_act (A : Matrix (Fin b) (Fin b) E) (g : (Fin (d * u) → Fin d) → E)
        (w₁ : Fin r → Fin b × Fin b) :
        ∑ z₁ : Fin r → Fin b × Fin b,
            (∏ i : Fin r, A (w₁ i).1 (z₁ i).1 * A (w₁ i).2 (z₁ i).2) * liftPair g z₁ =
          liftPair (fun v' => ∑ v : Fin (d * u) → Fin d,
            (∏ s : Fin (d * u), PairedCollisionAux.C2 ePair A (v' s) (v s)) * g v) w₁ := by
      dsimp only [liftPair]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hlhs :
          ∑ v : Fin (d * u) → Fin d, ∑ z₁ : Fin r → Fin b × Fin b,
              (∏ i : Fin r, A (w₁ i).1 (z₁ i).1 * A (w₁ i).2 (z₁ i).2) *
                (g v * ∏ s : Fin (d * u), PairedCollisionAux.pairVal (R := E) ePair (v s) (z₁ (eR s))) =
            ∑ v : Fin (d * u) → Fin d, g v *
              ∏ s : Fin (d * u),
                ∑ k : Fin d, PairedCollisionAux.C2 ePair A k (v s) *
                  PairedCollisionAux.pairVal (R := E) ePair k (w₁ (eR s)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hpull :
            ∑ z₁ : Fin r → Fin b × Fin b,
                (∏ i : Fin r, A (w₁ i).1 (z₁ i).1 * A (w₁ i).2 (z₁ i).2) *
                  (g v * ∏ s : Fin (d * u), PairedCollisionAux.pairVal (R := E) ePair (v s) (z₁ (eR s))) =
              g v * ∑ z₁ : Fin (d * u) → Fin b × Fin b,
                ∏ s : Fin (d * u),
                  (A (w₁ (eR s)).1 (z₁ s).1 * A (w₁ (eR s)).2 (z₁ s).2) *
                    PairedCollisionAux.pairVal (R := E) ePair (v s) (z₁ s) := by
          rw [Finset.mul_sum]
          let eZ : (Fin r → Fin b × Fin b) ≃ (Fin (d * u) → Fin b × Fin b) :=
            Equiv.arrowCongr eR.symm (Equiv.refl _)
          rw [← Equiv.sum_comp eZ.symm]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          have hp : ∏ i : Fin r, A (w₁ i).1 (eZ.symm z₁ i).1 * A (w₁ i).2 (eZ.symm z₁ i).2 =
              ∏ s : Fin (d * u), A (w₁ (eR s)).1 (z₁ s).1 * A (w₁ (eR s)).2 (z₁ s).2 := by
            rw [← Equiv.prod_comp eR]
            refine Finset.prod_congr rfl fun s _ => ?_
            simp [eZ]
          have hq : ∏ s : Fin (d * u), PairedCollisionAux.pairVal (R := E) ePair (v s) (eZ.symm z₁ (eR s)) =
              ∏ s : Fin (d * u), PairedCollisionAux.pairVal (R := E) ePair (v s) (z₁ s) := by
            refine Finset.prod_congr rfl fun s _ => ?_
            simp [eZ]
          rw [hp, hq, ← mul_assoc, mul_comm _ (g v), mul_assoc, ← Finset.prod_mul_distrib]
        rw [hpull, ← Fintype.prod_sum (fun (s : Fin (d * u)) (z : Fin b × Fin b) =>
          (A (w₁ (eR s)).1 z.1 * A (w₁ (eR s)).2 z.2) *
            PairedCollisionAux.pairVal (R := E) ePair (v s) z)]
        congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        exact PairedCollisionAux.pair_intertwine ePair A (w₁ (eR s)) (v s)
      rw [hlhs]
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    -- Define the invariant family indexed by Fin t × ↥(ballotSet d u)
    let Idx2 := Fin t × ↥(PairedCollisionAux.ballotSet d u)
    let invFn (idx : Idx2) : Fin t → W → E := fun h w =>
      if h = idx.1 then
        liftPair (PairedCollisionAux.blockDet (R := E)
          (PairedCollisionAux.ballotEquiv idx.2.val idx.2.2)) w.1 * Dsingle w.2
      else 0
    have hmem_inv (idx : Idx2) : invFn idx ∈ invSpace := by
      intro A hA
      funext h w
      dsimp only [act]
      have hprod_sum :
          ∑ z : W, ((∏ i : Fin r, A (w.1 i).1 (z.1 i).1 * A (w.1 i).2 (z.1 i).2) *
            (∏ i : Fin l, A (w.2 i) (z.2 i))) * invFn idx h z =
          (if h = idx.1 then
            (∑ z₁ : Fin r → Fin b × Fin b,
              (∏ i : Fin r, A (w.1 i).1 (z₁ i).1 * A (w.1 i).2 (z₁ i).2) *
                liftPair (PairedCollisionAux.blockDet (R := E)
                  (PairedCollisionAux.ballotEquiv idx.2.val idx.2.2)) z₁) *
            (∑ z₂ : Fin l → Fin b, (∏ i : Fin l, A (w.2 i) (z₂ i)) * Dsingle z₂)
           else 0) := by
        split_ifs with hh
        · rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          simp only [invFn, if_pos hh]
          ring
        · refine Finset.sum_eq_zero fun z _ => ?_
          simp [invFn, hh]
      rw [hprod_sum]
      dsimp only [invFn]
      split_ifs with hh
      · rw [hDsingle_inv A hA w.2, hlift_act]
        congr 1
        congr 1
        funext v'
        have hbd := PairedCollisionAux.blockDet_act (R := E)
          (PairedCollisionAux.ballotEquiv idx.2.val idx.2.2)
          (PairedCollisionAux.C2 ePair A) v'
        have hdet1 := PairedCollisionAux.det_C2_eq_one ePair A hA
        rw [hdet1, one_pow, one_mul] at hbd
        exact hbd
      · rfl
    have hinv_sub_zero : (0 : Fin t → W → E) ∈ invSpace := by
      intro A _
      funext h w
      simp [act]
    have hinv_sub_add (f₁ f₂ : Fin t → W → E) (h₁ : f₁ ∈ invSpace) (h₂ : f₂ ∈ invSpace) :
        f₁ + f₂ ∈ invSpace := by
      intro A hA
      funext h w
      dsimp only [act, Pi.add_apply]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have e1 := congrFun (congrFun (h₁ A hA) h) w
      have e2 := congrFun (congrFun (h₂ A hA) h) w
      exact congrArg₂ (· + ·) e1 e2
    have hinv_sub_smul (a : E) (f₁ : Fin t → W → E) (h₁ : f₁ ∈ invSpace) :
        a • f₁ ∈ invSpace := by
      intro A hA
      funext h w
      dsimp only [act, Pi.smul_apply, smul_eq_mul]
      have hpull : ∀ z : W,
          ((∏ i : Fin r, A (w.1 i).1 (z.1 i).1 * A (w.1 i).2 (z.1 i).2) *
            (∏ i : Fin l, A (w.2 i) (z.2 i))) * (a * f₁ h z) =
          a * (((∏ i : Fin r, A (w.1 i).1 (z.1 i).1 * A (w.1 i).2 (z.1 i).2) *
            (∏ i : Fin l, A (w.2 i) (z.2 i))) * f₁ h z) := fun z => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      exact congrArg (a * ·) (congrFun (congrFun (h₁ A hA) h) w)
    have hmem_alt2 (idx : Idx2) : e (invFn idx) ∈ alt := by
      simp only [alt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.add_apply,
        Module.End.one_apply]
      intro j
      rw [he_eq (invFn idx) (hmem_inv idx) j]
      have hneg : (fun h w => invFn idx h (swapPair j w)) = -(invFn idx) := by
        funext h w
        simp only [invFn, swapPair, Pi.neg_apply]
        split_ifs with hh
        · rw [hlift_swap, neg_mul]
        · simp
      rw [hneg, map_neg, neg_add_cancel]
    let vecs2 : Idx2 → ↥alt := fun idx => ⟨e (invFn idx), hmem_alt2 idx⟩
    have hli2 : LinearIndependent E vecs2 := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum
      have hsum_in : ∑ idx : Idx2, coeff idx • invFn idx ∈ invSpace := by
        refine Finset.sum_induction _ (fun f => f ∈ invSpace) hinv_sub_add hinv_sub_zero ?_
        intro idx _
        exact hinv_sub_smul (coeff idx) (invFn idx) (hmem_inv idx)
      have hsumH : e (∑ idx : Idx2, coeff idx • invFn idx) = 0 := by
        rw [map_sum]
        have hval := congrArg Subtype.val hsum
        simpa [vecs2] using hval
      have hsumF : ∑ idx : Idx2, coeff idx • invFn idx = 0 :=
        he_inj hsum_in hinv_sub_zero (hsumH.trans (map_zero e).symm)
      intro ⟨h0, b0⟩
      -- Fix h = h0 and evaluate at w₂ = w₂_base and sorted w₁ from v0 : Fin (d*u) → Fin d
      have hcomb : ∑ b' : ↥(PairedCollisionAux.ballotSet d u),
          coeff (h0, b') • PairedCollisionAux.blockDet (R := E)
            (PairedCollisionAux.ballotEquiv b'.val b'.2) = 0 := by
        funext v0
        have hev := congrFun (congrFun hsumF h0) (fun i => (ePair (v0 (eR.symm i))).val, w₂_base)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev ⊢
        rw [Fintype.sum_prod_type] at hev
        rw [Finset.sum_eq_single h0] at hev
        · refine (Eq.trans ?_ hev)
          refine Finset.sum_congr rfl fun b' _ => ?_
          simp only [invFn, if_pos rfl, hDsingle_base, mul_one, hlift_eval]
        · intro h1 _ hh1
          refine Finset.sum_eq_zero fun b' _ => ?_
          simp [invFn, hh1.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact (Fintype.linearIndependent_iff.mp
        (PairedCollisionAux.ballot_blockDet_linearIndependent (K := E) d u)
        (fun b' => coeff (h0, b')) hcomb) b0
    have hcard_le := hli2.fintype_card_le_finrank
    have hcard_idx2 : Fintype.card Idx2 = t * (PairedCollisionAux.ballotSet d u).card := by
      simp [Idx2]
    rw [hcard_idx2] at hcard_le
    have hbal_eq : (PairedCollisionAux.ballotSet d u).card *
        ∏ j ∈ Finset.range d, Nat.factorial (u + j) =
      Nat.factorial r * ∏ j ∈ Finset.range d, Nat.factorial j := by
      rw [← hdu]
      exact PairedCollisionAux.ballotSet_card_mul_z d u hd_pos
    calc t * (Nat.factorial r * ∏ j ∈ Finset.range d, Nat.factorial j)
        = t * ((PairedCollisionAux.ballotSet d u).card *
            ∏ j ∈ Finset.range d, Nat.factorial (u + j)) := by rw [← hbal_eq]
      _ = (t * (PairedCollisionAux.ballotSet d u).card) *
            ∏ j ∈ Finset.range d, Nat.factorial (u + j) := by ring
      _ ≤ Module.finrank E alt * ∏ j ∈ Finset.range d, Nat.factorial (u + j) :=
          Nat.mul_le_mul_right _ hcard_le
