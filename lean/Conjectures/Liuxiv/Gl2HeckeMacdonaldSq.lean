import Mathlib

namespace Conjectures.Liuxiv.Gl2HeckeMacdonaldSqProof

private abbrev LAlg := AddMonoidAlgebra ℝ (ℤ × ℤ)

private noncomputable def mon (i j : ℤ) : LAlg :=
  AddMonoidAlgebra.single (R := ℝ) (i, j) 1

private lemma mon_mul (i₁ j₁ i₂ j₂ : ℤ) : mon i₁ j₁ * mon i₂ j₂ = mon (i₁ + i₂) (j₁ + j₂) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

private lemma mon_zero : mon 0 0 = 1 := rfl

private lemma coeff_mon (i j a b : ℤ) :
    (mon i j).coeff (a, b) = if (i, j) = (a, b) then 1 else 0 := by
  classical
  simp [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_add_apply (f g : LAlg) (p : ℤ × ℤ) :
    (f + g).coeff p = f.coeff p + g.coeff p := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma coeff_sub_apply (f g : LAlg) (p : ℤ × ℤ) :
    (f - g).coeff p = f.coeff p - g.coeff p := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private lemma coeff_smul_apply (c : ℝ) (f : LAlg) (p : ℤ × ℤ) :
    (c • f).coeff p = c * f.coeff p := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma coeff_sum_apply {ι : Type*} (s : Finset ι) (F : ι → LAlg) (p : ℤ × ℤ) :
    (∑ x ∈ s, F x).coeff p = ∑ x ∈ s, (F x).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_apply, ih]

private lemma coeff_mon_mul (w₁ w₂ : ℤ) (f : LAlg) (a b : ℤ) :
    (mon w₁ w₂ * f).coeff (a, b) = f.coeff (a - w₁, b - w₂) := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨p1, p2⟩
    simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    have h1 : mon w₁ w₂ * AddMonoidAlgebra.single (p1, p2) (1 : ℝ) =
        AddMonoidAlgebra.single (w₁ + p1, w₂ + p2) 1 := by
      simp [mon, AddMonoidAlgebra.single_mul_single]
    rw [h1, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : (w₁ + p1, w₂ + p2) = (a, b)
    · have hp : (p1, p2) = (a - w₁, b - w₂) := by
        simp only [Prod.mk.injEq] at h ⊢
        omega
      simp [h, hp]
    · have hp : (p1, p2) ≠ (a - w₁, b - w₂) := by
        intro hp; apply h; rw [Prod.mk.injEq] at hp ⊢; omega
      simp [h, hp]
  | add f₁ f₂ h1 h2 =>
    rw [mul_add, coeff_add_apply, coeff_add_apply, h1, h2]
  | smul r f₁ h1 =>
    rw [mul_smul_comm, coeff_smul_apply, coeff_smul_apply, h1]

private def isSym (f : LAlg) : Prop :=
  ∀ i j : ℤ, f.coeff (i, j) = f.coeff (j, i)

private lemma isSym_zero : isSym 0 := fun _ _ => by simp
private lemma isSym_one : isSym 1 := fun i j => by
  change (mon 0 0).coeff (i, j) = (mon 0 0).coeff (j, i)
  simp only [coeff_mon, Prod.mk.injEq]
  by_cases h : 0 = i ∧ 0 = j <;> simp [h, and_comm]

private lemma isSym_add {f g : LAlg} (hf : isSym f) (hg : isSym g) : isSym (f + g) := fun i j => by
  rw [coeff_add_apply, coeff_add_apply, hf i j, hg i j]

private lemma isSym_sub {f g : LAlg} (hf : isSym f) (hg : isSym g) : isSym (f - g) := fun i j => by
  rw [coeff_sub_apply, coeff_sub_apply, hf i j, hg i j]

private lemma isSym_smul (c : ℝ) {f : LAlg} (hf : isSym f) : isSym (c • f) := fun i j => by
  rw [coeff_smul_apply, coeff_smul_apply, hf i j]

private lemma isSym_mul_mon_diag (w : ℤ) {f : LAlg} (hf : isSym f) : isSym (mon w w * f) := fun i j => by
  rw [coeff_mon_mul, coeff_mon_mul, hf]

private lemma isSym_mul_p (c : ℝ) {f : LAlg} (hf : isSym f) :
    isSym ((c • (mon 1 0 + mon 0 1)) * f) := fun i j => by
  rw [smul_mul_assoc, add_mul, coeff_smul_apply, coeff_smul_apply,
    coeff_add_apply, coeff_add_apply,
    coeff_mon_mul, coeff_mon_mul, coeff_mon_mul, coeff_mon_mul]
  simp only [sub_zero]
  rw [hf (i - 1) j, hf i (j - 1), add_comm]

private noncomputable def chebP (q : ℕ) : ℕ → LAlg
  | 0 => 1
  | 1 => Real.sqrt q • (mon 1 0 + mon 0 1)
  | 2 => (Real.sqrt q • (mon 1 0 + mon 0 1)) * (Real.sqrt q • (mon 1 0 + mon 0 1)) -
      ((q : ℝ) + 1) • mon 1 1
  | d + 3 => (Real.sqrt q • (mon 1 0 + mon 0 1)) * chebP q (d + 2) -
      (q : ℝ) • (mon 1 1 * chebP q (d + 1))

private lemma chebP_isSym (q : ℕ) : ∀ d : ℕ, isSym (chebP q d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => exact isSym_one
    | 1 =>
      have h1 : isSym (mon 1 0 + mon 0 1) := fun i j => by
        rw [coeff_add_apply, coeff_add_apply, coeff_mon, coeff_mon,
          coeff_mon, coeff_mon]
        by_cases h1 : (1, 0) = (i, j) <;> by_cases h2 : (0, 1) = (i, j)
        · simp [Prod.mk.injEq] at h1 h2; omega
        · simp only [Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩; simp
        · simp only [Prod.mk.injEq] at h1 h2
          rcases h2 with ⟨rfl, rfl⟩; simp
        · have h1' : ¬ ((1 : ℤ), (0 : ℤ)) = (j, i) := by
            simp only [Prod.mk.injEq] at h1 h2 ⊢; omega
          have h2' : ¬ ((0 : ℤ), (1 : ℤ)) = (j, i) := by
            simp only [Prod.mk.injEq] at h1 h2 ⊢; omega
          simp [h1, h2, h1', h2']
      exact isSym_smul _ h1
    | 2 =>
      refine isSym_sub (isSym_mul_p _ (ih 1 (by omega))) ?_
      have h11 : isSym (mon 1 1) := fun i j => by
        simp only [coeff_mon, Prod.mk.injEq]
        by_cases h : 1 = i ∧ 1 = j <;> simp [h, and_comm]
      exact isSym_smul _ h11
    | d + 3 =>
      exact isSym_sub (isSym_mul_p _ (ih (d + 2) (by omega)))
        (isSym_smul _ (isSym_mul_mon_diag 1 (ih (d + 1) (by omega))))

private lemma chebP_props (q : ℕ) : ∀ d : ℕ,
    (∀ i j : ℤ, (chebP q d).coeff (i, j) ≠ 0 → i + j = (d : ℤ) ∧ 0 ≤ i ∧ 0 ≤ j) ∧
    (chebP q d).coeff ((d : ℤ), 0) = (Real.sqrt q) ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      refine ⟨?_, ?_⟩
      · intro i j h
        change (mon 0 0).coeff (i, j) ≠ 0 at h
        rw [coeff_mon] at h
        by_cases heq : ((0 : ℤ), (0 : ℤ)) = (i, j)
        · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; omega
        · simp [heq] at h
      · change (mon 0 0).coeff (0, 0) = 1
        simp [coeff_mon]
    | 1 =>
      refine ⟨?_, ?_⟩
      · intro i j h
        simp only [chebP, coeff_smul_apply, coeff_add_apply, coeff_mon] at h
        by_cases h1 : ((1 : ℤ), (0 : ℤ)) = (i, j)
        · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; omega
        · by_cases h2 : ((0 : ℤ), (1 : ℤ)) = (i, j)
          · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩; omega
          · simp [h1, h2] at h
      · simp [chebP, coeff_smul_apply, coeff_add_apply, coeff_mon]
    | 2 =>
      obtain ⟨h1_supp, h1_lead⟩ := ih 1 (by omega)
      have h2_eq : chebP q 2 =
          (Real.sqrt q • (mon 1 0 + mon 0 1)) * chebP q 1 - ((q : ℝ) + 1) • mon 1 1 := rfl
      refine ⟨?_, ?_⟩
      · intro i j h
        rw [h2_eq, coeff_sub_apply, smul_mul_assoc, add_mul, coeff_smul_apply, coeff_add_apply,
          coeff_mon_mul, coeff_mon_mul, coeff_smul_apply, coeff_mon] at h
        by_cases h11 : ((1 : ℤ), (1 : ℤ)) = (i, j)
        · simp only [Prod.mk.injEq] at h11; rcases h11 with ⟨rfl, rfl⟩; omega
        · simp only [h11, ↓reduceIte, mul_zero, sub_zero] at h
          have hnz : (chebP q 1).coeff (i - 1, j) ≠ 0 ∨ (chebP q 1).coeff (i, j - 1) ≠ 0 := by
            by_contra hboth
            push Not at hboth
            rcases hboth with ⟨ha, hb⟩
            simp [ha, hb] at h
          rcases hnz with ha | hb
          · obtain ⟨hs, hi, hj⟩ := h1_supp (i - 1) j ha; omega
          · obtain ⟨hs, hi, hj⟩ := h1_supp i (j - 1) hb; omega
      · rw [h2_eq, coeff_sub_apply, smul_mul_assoc, add_mul, coeff_smul_apply, coeff_add_apply,
          coeff_mon_mul, coeff_mon_mul, coeff_smul_apply, coeff_mon]
        have hne11 : ¬ ((1 : ℤ), (1 : ℤ)) = ((2 : ℤ), 0) := by simp
        have h0_neg : (chebP q 1).coeff ((2 : ℤ), 0 - 1) = 0 := by
          by_contra hnz
          obtain ⟨_, _, hj⟩ := h1_supp (2 : ℤ) (0 - 1) hnz; omega
        have h1_eq : (chebP q 1).coeff ((2 : ℤ) - 1, 0) = (Real.sqrt q) ^ 1 := by
          simpa using h1_lead
        have hcast2 : ((2 : ℕ) : ℤ) = (2 : ℤ) := rfl
        rw [hcast2, sub_zero, sub_zero, h1_eq, h0_neg, if_neg hne11]
        ring
    | d + 3 =>
      obtain ⟨h2_supp, h2_lead⟩ := ih (d + 2) (by omega)
      obtain ⟨h1_supp, _⟩ := ih (d + 1) (by omega)
      have h3_eq : chebP q (d + 3) =
          (Real.sqrt q • (mon 1 0 + mon 0 1)) * chebP q (d + 2) -
            (q : ℝ) • (mon 1 1 * chebP q (d + 1)) := rfl
      refine ⟨?_, ?_⟩
      · intro i j h
        rw [h3_eq, coeff_sub_apply, smul_mul_assoc, add_mul, coeff_smul_apply, coeff_add_apply,
          coeff_mon_mul, coeff_mon_mul, coeff_smul_apply, coeff_mon_mul] at h
        by_cases ha : (chebP q (d + 2)).coeff (i - 1, j) ≠ 0
        · obtain ⟨hs, hi, hj⟩ := h2_supp (i - 1) j ha; omega
        · by_cases hb : (chebP q (d + 2)).coeff (i, j - 1) ≠ 0
          · obtain ⟨hs, hi, hj⟩ := h2_supp i (j - 1) hb; omega
          · by_cases hc : (chebP q (d + 1)).coeff (i - 1, j - 1) ≠ 0
            · obtain ⟨hs, hi, hj⟩ := h1_supp (i - 1) (j - 1) hc; omega
            · push Not at ha hb hc
              simp [ha, hb, hc] at h
      · rw [h3_eq, coeff_sub_apply, smul_mul_assoc, add_mul, coeff_smul_apply, coeff_add_apply,
          coeff_mon_mul, coeff_mon_mul, coeff_smul_apply, coeff_mon_mul]
        have h0a : (chebP q (d + 2)).coeff (((d + 3 : ℕ) : ℤ), 0 - 1) = 0 := by
          by_contra hnz; obtain ⟨_, _, hj⟩ := h2_supp _ _ hnz; omega
        have h0b : (chebP q (d + 1)).coeff (((d + 3 : ℕ) : ℤ) - 1, 0 - 1) = 0 := by
          by_contra hnz; obtain ⟨_, _, hj⟩ := h1_supp _ _ hnz; omega
        have hlead' : (chebP q (d + 2)).coeff (((d + 3 : ℕ) : ℤ) - 1, 0) = (Real.sqrt q) ^ (d + 2) := by
          have heq : (((d + 3 : ℕ) : ℤ) - 1) = ((d + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [heq]
          exact h2_lead
        rw [sub_zero, sub_zero, hlead', h0a, h0b]
        ring

private lemma main_proof (q : ℕ) (hq : 2 ≤ q)
    (V : Type) (δ : V → V → ℕ) (N : V → Finset V)
    (hNcard : ∀ x, (N x).card = q + 1)
    (hδ0 : ∀ x y, δ x y = 0 ↔ x = y)
    (hstep : ∀ x y, (∀ z ∈ N x, δ z y + 1 = δ x y ∨ δ z y = δ x y + 1) ∧
      (x ≠ y → ∃! z, z ∈ N x ∧ δ z y + 1 = δ x y))
    (hδ_surj : ∀ e, ∃ x y, δ x y = e)
    (A : Type) [CommRing A] [Algebra ℝ A] (T : Module.Basis (ℕ × ℤ) ℝ A)
    (hT00 : T (0, 0) = 1)
    (hTshift : ∀ z d w, T (0, z) * T (d, w) = T (d, z + w))
    (hTrepr : ∀ d w x y v, (T.repr (T (1, 0) * T (d, w))) (δ x y, v) =
      ∑ z ∈ N x, if δ z y = d ∧ (δ x y : ℤ) + 2 * v = 1 + d + 2 * w then 1 else 0) :
    let L := AddMonoidAlgebra ℝ (ℤ × ℤ)
    let m := fun i j : ℤ => AddMonoidAlgebra.single (R := ℝ) (i, j) 1
    T (1, 0) * T (1, 0) = T (2, 0) + (q + 1) • T (0, 1) ∧
    ∃ S : A →ₐ[ℝ] L, S (T (1, 0)) = Real.sqrt q • (m 1 0 + m 0 1) ∧
      (∀ z, S (T (0, z)) = m z z) ∧ Function.Injective S ∧
      ∀ f : L, (∃ a, S a = f) ↔ ∀ i j : ℤ, f.coeff (i, j) = f.coeff (j, i) := by
  classical
  intro L m
  -- Step 1: Compute T (1, 0) * T (d, w) for all d, w
  have hcount_down : ∀ (e : ℕ) (x y : V), δ x y = e → 0 < e →
      ((N x).filter fun z => δ z y + 1 = e).card = 1 := by
    intro e x y hxy he
    have hne : x ≠ y := by intro h; rw [(hδ0 x y).mpr h] at hxy; omega
    obtain ⟨z₀, ⟨hz₀N, hz₀δ⟩, huniq⟩ := (hstep x y).2 hne
    have hfilt : (N x).filter (fun z => δ z y + 1 = e) = {z₀} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzN, hzδ⟩; exact huniq z ⟨hzN, by omega⟩
      · rintro rfl; exact ⟨hz₀N, by omega⟩
    rw [hfilt, Finset.card_singleton]
  have hcount_up : ∀ (e : ℕ) (x y : V), δ x y = e →
      ((N x).filter fun z => δ z y = e + 1).card = if e = 0 then q + 1 else q := by
    intro e x y hxy
    by_cases he : e = 0
    · subst he
      have hfilt : (N x).filter (fun z => δ z y = 1) = N x := by
        ext z
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hz
        rcases (hstep x y).1 z hz with h1 | h2 <;> omega
      simp [hfilt, hNcard x]
    · have hpart : (N x).filter (fun z => δ z y = e + 1) ∪
          (N x).filter (fun z => δ z y + 1 = e) = N x := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          rcases (hstep x y).1 z hz with h1 | h2
          · right; exact ⟨hz, by omega⟩
          · left; exact ⟨hz, by omega⟩
      have hdisj : Disjoint ((N x).filter fun z => δ z y = e + 1)
          ((N x).filter fun z => δ z y + 1 = e) := by
        rw [Finset.disjoint_filter]
        intro z _ h1 h2; omega
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hpart, hNcard x, hcount_down e x y hxy (Nat.pos_of_ne_zero he)] at hsum
      simp only [he, ↓reduceIte]
      omega
  have hmul_1 : ∀ w : ℤ, T (1, 0) * T (1, w) = T (2, w) + ((q : ℝ) + 1) • T (0, w + 1) := by
    intro w
    apply T.repr.injective
    ext ⟨e, v⟩
    obtain ⟨x, y, hxy⟩ := hδ_surj e
    rw [← hxy, hTrepr 1 w x y v, map_add, map_smul, T.repr_self, T.repr_self]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Prod.mk.injEq, Nat.cast_one]
    rw [hxy]
    by_cases he0 : e = 0
    · subst he0
      have h1 : (∑ z ∈ N x, if δ z y = 1 ∧ ((0 : ℕ) : ℤ) + 2 * v = 1 + 1 + 2 * w then (1 : ℝ) else 0) =
          if v = w + 1 then (q : ℝ) + 1 else 0 := by
        by_cases hv : v = w + 1
        · rw [hv, if_pos rfl]
          have hfilt : (∑ z ∈ N x, if δ z y = 1 ∧ ((0 : ℕ) : ℤ) + 2 * (w + 1) = 1 + 1 + 2 * w then (1 : ℝ) else 0) =
              (((N x).filter fun z => δ z y = 1).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            split_ifs <;> first | rfl | omega
          rw [hfilt, hcount_up 0 x y hxy]
          simp
        · rw [if_neg hv]
          refine Finset.sum_eq_zero fun z _ => ?_
          split_ifs with hc
          · omega
          · rfl
      rw [h1]
      by_cases hv : v = w + 1
      · rw [hv]; simp
      · have hv' : ¬ w + 1 = v := Ne.symm hv
        simp [hv, hv']
    · by_cases he2 : e = 2
      · subst he2
        have h1 : (∑ z ∈ N x, if δ z y = 1 ∧ ((2 : ℕ) : ℤ) + 2 * v = 1 + 1 + 2 * w then (1 : ℝ) else 0) =
            if v = w then 1 else 0 := by
          by_cases hv : v = w
          · rw [hv, if_pos rfl]
            have hfilt : (∑ z ∈ N x, if δ z y = 1 ∧ ((2 : ℕ) : ℤ) + 2 * w = 1 + 1 + 2 * w then (1 : ℝ) else 0) =
                (((N x).filter fun z => δ z y + 1 = 2).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              split_ifs <;> first | rfl | omega
            rw [hfilt, hcount_down 2 x y hxy (by omega)]
            simp
          · rw [if_neg hv]
            refine Finset.sum_eq_zero fun z _ => ?_
            split_ifs with hc
            · omega
            · rfl
        rw [h1]
        by_cases hv : v = w
        · rw [hv]; simp
        · have hv' : ¬ w = v := Ne.symm hv
          simp [hv, hv']
      · have hzero : (∑ z ∈ N x, if δ z y = 1 ∧ (e : ℤ) + 2 * v = 1 + 1 + 2 * w then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hne1 : δ z y ≠ 1 := by
            rcases (hstep x y).1 z hz with h1 | h2 <;> omega
          simp [hne1]
        have he2' : ¬ 2 = e := Ne.symm he2
        have he0' : ¬ 0 = e := Ne.symm he0
        rw [hzero]
        simp [he2', he0']
  have hquad : T (1, 0) * T (1, 0) = T (2, 0) + (q + 1) • T (0, 1) := by
    have h := hmul_1 0
    have hsmul : ((q : ℝ) + 1) • T (0, 1) = (q + 1) • T (0, 1) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ (q + 1) (T (0, 1))]
      push_cast; rfl
    simpa [hsmul] using h
  have hmul_ge2 : ∀ (d : ℕ) (w : ℤ), 2 ≤ d →
      T (1, 0) * T (d, w) = T (d + 1, w) + (q : ℝ) • T (d - 1, w + 1) := by
    intro d w hd2
    apply T.repr.injective
    ext ⟨e, v⟩
    obtain ⟨x, y, hxy⟩ := hδ_surj e
    rw [← hxy, hTrepr d w x y v, map_add, map_smul, T.repr_self, T.repr_self]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Prod.mk.injEq]
    rw [hxy]
    by_cases hed1 : e = d + 1
    · subst hed1
      have h1 : (∑ z ∈ N x, if δ z y = d ∧ ((d + 1 : ℕ) : ℤ) + 2 * v = 1 + d + 2 * w then (1 : ℝ) else 0) =
          if v = w then 1 else 0 := by
        by_cases hv : v = w
        · rw [hv, if_pos rfl]
          have hfilt : (∑ z ∈ N x, if δ z y = d ∧ ((d + 1 : ℕ) : ℤ) + 2 * w = 1 + d + 2 * w then (1 : ℝ) else 0) =
              (((N x).filter fun z => δ z y + 1 = d + 1).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            split_ifs <;> first | rfl | omega
          rw [hfilt, hcount_down (d + 1) x y hxy (by omega)]
          simp
        · rw [if_neg hv]
          refine Finset.sum_eq_zero fun z _ => ?_
          split_ifs with hc
          · omega
          · rfl
      rw [h1]
      have hne_sub : ¬ d - 1 = d + 1 := by omega
      by_cases hv : v = w
      · rw [hv]; simp [hne_sub]
      · have hv' : ¬ w = v := Ne.symm hv
        simp [hv, hv', hne_sub]
    · by_cases hedm1 : e = d - 1
      · subst hedm1
        have hpos : d - 1 ≠ 0 := by omega
        have h1 : (∑ z ∈ N x, if δ z y = d ∧ ((d - 1 : ℕ) : ℤ) + 2 * v = 1 + d + 2 * w then (1 : ℝ) else 0) =
            if v = w + 1 then (q : ℝ) else 0 := by
          by_cases hv : v = w + 1
          · rw [hv, if_pos rfl]
            have hfilt : (∑ z ∈ N x, if δ z y = d ∧ ((d - 1 : ℕ) : ℤ) + 2 * (w + 1) = 1 + d + 2 * w then (1 : ℝ) else 0) =
                (((N x).filter fun z => δ z y = (d - 1) + 1).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
              split_ifs <;> first | rfl | omega
            rw [hfilt, hcount_up (d - 1) x y hxy]
            simp [hpos]
          · rw [if_neg hv]
            refine Finset.sum_eq_zero fun z _ => ?_
            split_ifs with hc
            · omega
            · rfl
        rw [h1]
        have hne_add : ¬ d + 1 = d - 1 := by omega
        by_cases hv : v = w + 1
        · rw [hv]; simp [hne_add]
        · have hv' : ¬ w + 1 = v := Ne.symm hv
          simp [hv, hv', hne_add]
      · have hzero : (∑ z ∈ N x, if δ z y = d ∧ (e : ℤ) + 2 * v = 1 + d + 2 * w then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hne : δ z y ≠ d := by
            rcases (hstep x y).1 z hz with h1 | h2 <;> omega
          simp [hne]
        have hne1 : ¬ d + 1 = e := Ne.symm hed1
        have hne2 : ¬ d - 1 = e := Ne.symm hedm1
        rw [hzero]
        simp [hne1, hne2]
  -- Step 2: Construct S : A →ₐ[ℝ] L via basis T
  let Slin : A →ₗ[ℝ] LAlg := T.constr ℝ (fun p : ℕ × ℤ => mon p.2 p.2 * chebP q p.1)
  have hSlin_T : ∀ d w, Slin (T (d, w)) = mon w w * chebP q d := fun d w => by
    simp [Slin]
  have hSlin_one : Slin 1 = 1 := by
    rw [← hT00, hSlin_T, chebP, mon_zero, mul_one]
  have hSlin_shift : ∀ (z : ℤ) (b : A), Slin (T (0, z) * b) = mon z z * Slin b := by
    intro z
    have hlin : (Slin.comp (LinearMap.mulLeft ℝ (T (0, z)))) =
        (LinearMap.mulLeft ℝ (mon z z)).comp Slin := by
      apply T.ext
      rintro ⟨d, w⟩
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hTshift, hSlin_T,
        ← mul_assoc, mon_mul]
    exact fun b => LinearMap.congr_fun hlin b
  have hSlin_T10 : ∀ b : A, Slin (T (1, 0) * b) = chebP q 1 * Slin b := by
    have hlin : (Slin.comp (LinearMap.mulLeft ℝ (T (1, 0)))) =
        (LinearMap.mulLeft ℝ (chebP q 1)).comp Slin := by
      apply T.ext
      rintro ⟨d, w⟩
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      match d with
      | 0 =>
        have h1 : T (1, 0) * T (0, w) = T (1, w) := by
          rw [mul_comm, hTshift]; simp
        rw [h1, hSlin_T, hSlin_T, chebP, mul_one, mul_comm]
      | 1 =>
        rw [hmul_1 w, map_add, map_smul, hSlin_T, hSlin_T, hSlin_T]
        simp only [chebP, mul_sub, mul_smul_comm, ← mul_assoc, mon_mul]
        have heq : mon (w + 1) (w + 1) = mon w w * mon 1 1 := by rw [mon_mul]
        rw [heq, mul_one]
        simp only [Algebra.smul_def]
        ring
      | d + 2 =>
        rw [hmul_ge2 (d + 2) w (by omega), map_add, map_smul, hSlin_T, hSlin_T, hSlin_T]
        have hsub : d + 2 - 1 = d + 1 := by omega
        rw [hsub]
        have hcheb : chebP q (d + 3) = chebP q 1 * chebP q (d + 2) -
            (q : ℝ) • (mon 1 1 * chebP q (d + 1)) := rfl
        rw [hcheb, mul_sub, mul_smul_comm]
        have heq : mon (w + 1) (w + 1) = mon w w * mon 1 1 := by rw [mon_mul]
        rw [heq, mul_assoc]
        simp only [Algebra.smul_def]
        ring
    exact fun b => LinearMap.congr_fun hlin b
  have hSlin_Td0 : ∀ (d : ℕ) (b : A), Slin (T (d, 0) * b) = Slin (T (d, 0)) * Slin b := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro b
      match d with
      | 0 => rw [hT00, one_mul, hSlin_one, one_mul]
      | 1 => rw [hSlin_T10, hSlin_T, mon_zero, one_mul]
      | 2 =>
        have hT2 : T (2, 0) = T (1, 0) * T (1, 0) - ((q : ℝ) + 1) • T (0, 1) := by
          have h := hmul_1 0
          simpa [eq_sub_iff_add_eq] using h.symm
        rw [hT2, sub_mul, mul_assoc, smul_mul_assoc, map_sub, map_smul,
          hSlin_T10, hSlin_T10, hSlin_shift, map_sub, map_smul, hSlin_T10, hSlin_T, hSlin_T]
        simp only [mon_zero, one_mul, chebP, mul_one, Algebra.smul_def]
        ring
      | d + 3 =>
        have hT3 : T (d + 3, 0) = T (1, 0) * T (d + 2, 0) - (q : ℝ) • (T (0, 1) * T (d + 1, 0)) := by
          have h := hmul_ge2 (d + 2) 0 (by omega)
          have hsub : d + 2 - 1 = d + 1 := by omega
          have hsh : T (0, 1) * T (d + 1, 0) = T (d + 1, 1) := by rw [hTshift]; simp
          rw [hsub, zero_add, ← hsh] at h
          exact eq_sub_of_add_eq h.symm
        rw [hT3, sub_mul, mul_assoc, smul_mul_assoc, mul_assoc, map_sub, map_smul,
          hSlin_T10, ih (d + 2) (by omega), hSlin_shift, ih (d + 1) (by omega),
          map_sub, map_smul, hSlin_T10, hSlin_shift]
        simp only [Algebra.smul_def]
        ring
  have hSlin_mul : ∀ a b : A, Slin (a * b) = Slin a * Slin b := by
    intro a b
    have hlin : (Slin.comp (LinearMap.mulRight ℝ b)) =
        (LinearMap.mulRight ℝ (Slin b)).comp Slin := by
      apply T.ext
      rintro ⟨d, w⟩
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
      have hdw : T (d, w) = T (0, w) * T (d, 0) := by rw [hTshift]; simp
      rw [hdw, mul_assoc, hSlin_shift, hSlin_Td0, hSlin_shift, mul_assoc]
    exact LinearMap.congr_fun hlin a
  let S : A →ₐ[ℝ] L :=
    { toFun := Slin
      map_one' := hSlin_one
      map_mul' := hSlin_mul
      map_zero' := Slin.map_zero
      map_add' := Slin.map_add
      commutes' := fun r => by
        change Slin (algebraMap ℝ A r) = algebraMap ℝ L r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hSlin_one] }
  have hS_T : ∀ d w, S (T (d, w)) = mon w w * chebP q d := hSlin_T
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  -- Step 3: Injectivity of S
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hsupp_non : (T.repr a).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact ha0 (T.repr.injective (by simpa using h0))
    obtain ⟨⟨d₀, w₀⟩, hmem₀, hmax₀⟩ :=
      Finset.exists_max_image (T.repr a).support (fun p : ℕ × ℤ => p.1) hsupp_non
    have hSa_exp : S a = ∑ p ∈ (T.repr a).support, (T.repr a p) • (mon p.2 p.2 * chebP q p.1) := by
      have ha_eq : a = ∑ p ∈ (T.repr a).support, (T.repr a p) • T p := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (T.linearCombination_repr a).symm
      conv_lhs => rw [ha_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [map_smul, hS_T]
    have hcoeff0 : (S a).coeff ((d₀ : ℤ) + w₀, w₀) = 0 := by rw [ha]; simp
    rw [hSa_exp] at hcoeff0
    have hsum_coeff : (∑ p ∈ (T.repr a).support, (T.repr a p) • (mon p.2 p.2 * chebP q p.1)).coeff
        ((d₀ : ℤ) + w₀, w₀) =
        ∑ p ∈ (T.repr a).support, (T.repr a p) * (chebP q p.1).coeff ((d₀ : ℤ) + w₀ - p.2, w₀ - p.2) := by
      rw [coeff_sum_apply]
      refine Finset.sum_congr rfl fun p _ => by
        rw [coeff_smul_apply, coeff_mon_mul]
    rw [hsum_coeff, Finset.sum_eq_single (d₀, w₀)] at hcoeff0
    · simp only [add_sub_cancel_right, sub_self, (chebP_props q d₀).2] at hcoeff0
      have hc_ne : T.repr a (d₀, w₀) ≠ 0 := Finsupp.mem_support_iff.mp hmem₀
      exact mul_ne_zero hc_ne (pow_ne_zero d₀ (ne_of_gt hsqrt_pos)) hcoeff0
    · rintro ⟨d, w⟩ hmem hne
      by_cases hnz : (chebP q d).coeff ((d₀ : ℤ) + w₀ - w, w₀ - w) = 0
      · simp [hnz]
      · exfalso
        obtain ⟨hsum, _, hj⟩ := (chebP_props q d).1 _ _ hnz
        have hd_le : d ≤ d₀ := hmax₀ (d, w) hmem
        apply hne
        exact Prod.ext (by omega) (by omega)
    · intro hnot; exact (hnot hmem₀).elim
  -- Step 4: Image of S = symmetric Laurent polynomials
  have hS_sym : ∀ a : A, isSym (S a) := by
    intro a
    have ha_eq : a = ∑ p ∈ (T.repr a).support, (T.repr a p) • T p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (T.linearCombination_repr a).symm
    rw [ha_eq, map_sum]
    have hsum_sym : ∀ s : Finset (ℕ × ℤ),
        isSym (∑ p ∈ s, S ((T.repr a p) • T p)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [isSym_zero]
      | @insert p s' hp ih =>
        rw [Finset.sum_insert hp]
        refine isSym_add ?_ ih
        rw [map_smul, hS_T]
        exact isSym_smul _ (isSym_mul_mon_diag _ (chebP_isSym q p.1))
    exact hsum_sym _
  have hsym_in_range : ∀ (D : ℕ) (f : L), isSym f →
      (∀ i j : ℤ, f.coeff (i, j) ≠ 0 → (i - j).natAbs ≤ D) → ∃ a : A, S a = f := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro f hfsym hfbdd
      let top : Finset (ℤ × ℤ) := f.coeff.support.filter fun p => p.1 - p.2 = (D : ℤ)
      let a₀ : A := ∑ p ∈ top, (f.coeff p / (Real.sqrt q) ^ D) • T (D, p.2)
      let f' : L := f - S a₀
      have hf'_sym : isSym f' := isSym_sub hfsym (hS_sym a₀)
      have hSa0_coeff : ∀ i j : ℤ,
          (S a₀).coeff (i, j) = ∑ p ∈ top,
            (f.coeff p / (Real.sqrt q) ^ D) * (chebP q D).coeff (i - p.2, j - p.2) := by
        intro i j
        dsimp only [a₀]
        rw [map_sum, coeff_sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, hS_T, coeff_smul_apply, coeff_mon_mul]
      have hSa0_bdd : ∀ i j : ℤ, (S a₀).coeff (i, j) ≠ 0 → (i - j).natAbs ≤ D := by
        intro i j hnz
        rw [hSa0_coeff] at hnz
        have hex : ∃ p ∈ top, (chebP q D).coeff (i - p.2, j - p.2) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hnz (Finset.sum_eq_zero fun p hp => by simp [hall p hp])
        obtain ⟨p, _, hp_nz⟩ := hex
        obtain ⟨hsum, hi, hj⟩ := (chebP_props q D).1 _ _ hp_nz
        omega
      have hSa0_top : ∀ i j : ℤ, i - j = (D : ℤ) → (S a₀).coeff (i, j) = f.coeff (i, j) := by
        intro i j hij
        rw [hSa0_coeff]
        by_cases hmem : (i, j) ∈ top
        · rw [Finset.sum_eq_single (i, j)]
          · have hsub : i - j = (D : ℤ) := hij
            rw [hsub, sub_self, (chebP_props q D).2]
            exact div_mul_cancel₀ _ (pow_ne_zero D (ne_of_gt hsqrt_pos))
          · intro p hp hne
            have h0 : (chebP q D).coeff (i - p.2, j - p.2) = 0 := by
              by_contra hnz
              obtain ⟨hsum, _, hj⟩ := (chebP_props q D).1 _ _ hnz
              have hpD : p.1 - p.2 = (D : ℤ) := (Finset.mem_filter.mp hp).2
              apply hne
              exact Prod.ext (by omega) (by omega)
            simp [h0]
          · intro hnot; exact (hnot hmem).elim
        · have hf0 : f.coeff (i, j) = 0 := by
            by_contra hnz
            exact hmem (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz, hij⟩)
          rw [hf0]
          refine Finset.sum_eq_zero fun p hp => ?_
          have h0 : (chebP q D).coeff (i - p.2, j - p.2) = 0 := by
            by_contra hnz
            obtain ⟨hsum, _, hj⟩ := (chebP_props q D).1 _ _ hnz
            have hpD : p.1 - p.2 = (D : ℤ) := (Finset.mem_filter.mp hp).2
            have hpeq : p = (i, j) := Prod.ext (by omega) (by omega)
            exact hmem (hpeq ▸ hp)
          simp [h0]
      have hf'_lt : ∀ i j : ℤ, f'.coeff (i, j) ≠ 0 → (i - j).natAbs < D := by
        intro i j hnz
        have hle : (i - j).natAbs ≤ D := by
          by_contra hgt
          push Not at hgt
          apply hnz
          have h1 : f.coeff (i, j) = 0 := by
            by_contra h; exact absurd (hfbdd i j h) (not_le_of_gt hgt)
          have h2 : (S a₀).coeff (i, j) = 0 := by
            by_contra h; exact absurd (hSa0_bdd i j h) (not_le_of_gt hgt)
          dsimp only [f']
          rw [coeff_sub_apply, h1, h2, sub_self]
        have hne : (i - j).natAbs ≠ D := by
          intro heq
          by_cases hsign : j ≤ i
          · have hij : i - j = (D : ℤ) := by omega
            apply hnz
            dsimp only [f']
            rw [coeff_sub_apply, hSa0_top i j hij, sub_self]
          · have hji : j - i = (D : ℤ) := by omega
            apply hnz
            rw [hf'_sym i j]
            dsimp only [f']
            rw [coeff_sub_apply, hSa0_top j i hji, sub_self]
        omega
      cases D with
      | zero =>
        have hf'0 : f' = 0 := by
          ext ⟨i, j⟩
          by_contra hnz
          have hlt := hf'_lt i j hnz
          omega
        refine ⟨a₀, ?_⟩
        exact (sub_eq_zero.mp hf'0).symm
      | succ D' =>
        obtain ⟨a', ha'⟩ := ih D' (Nat.lt_succ_self D') f' hf'_sym
          (fun i j hnz => Nat.lt_succ_iff.mp (hf'_lt i j hnz))
        refine ⟨a₀ + a', ?_⟩
        rw [map_add, ha']
        simp [f']
  refine ⟨hquad, S, ?_, ?_, hS_inj, ?_⟩
  · rw [hS_T, mon_zero, one_mul]; rfl
  · intro z; rw [hS_T, chebP, mul_one]; rfl
  · intro f
    constructor
    · rintro ⟨a, rfl⟩; exact hS_sym a
    · intro hfsym
      by_cases hf0 : f.coeff.support.Nonempty
      · obtain ⟨pmax, _, hmax⟩ :=
          Finset.exists_max_image f.coeff.support (fun p : ℤ × ℤ => (p.1 - p.2).natAbs) hf0
        exact hsym_in_range (pmax.1 - pmax.2).natAbs f hfsym
          (fun i j hnz => hmax (i, j) (Finsupp.mem_support_iff.mpr hnz))
      · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hf0
        have hf_zero : f = 0 := by
          ext p
          rw [hf0]
          rfl
        subst hf_zero
        exact ⟨0, map_zero S⟩

end Conjectures.Liuxiv.Gl2HeckeMacdonaldSqProof

theorem Conjectures.Liuxiv.Gl2HeckeMacdonaldSq : (∀ (q : ℕ), 2 ≤ q →
  ∀ (V : Type) (δ : V → V → ℕ) (N : V → Finset V),
    (∀ x, (N x).card = q+1) →
    (∀ x y, δ x y = 0 ↔ x = y) →
    (∀ x y, (∀ z ∈ N x, δ z y + 1 = δ x y ∨ δ z y = δ x y + 1) ∧
      (x ≠ y → ∃! z, z ∈ N x ∧ δ z y + 1 = δ x y)) →
    (∀ e, ∃ x y, δ x y = e) →
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (T : Module.Basis (ℕ × ℤ) ℝ A),
    T (0,0) = 1 →
    (∀ z d w, T (0,z) * T (d,w) = T (d,z+w)) →
    (∀ d w x y v, (T.repr (T (1,0) * T (d,w))) (δ x y,v) =
      ∑ z ∈ N x, if δ z y = d ∧ (δ x y : ℤ) + 2*v = 1 + d + 2*w
        then 1 else 0) →
    let L := AddMonoidAlgebra ℝ (ℤ × ℤ)
    let m := fun i j : ℤ => AddMonoidAlgebra.single (R := ℝ) (i,j) 1
    T (1,0) * T (1,0) = T (2,0) + (q+1) • T (0,1) ∧
    ∃ S : A →ₐ[ℝ] L, S (T (1,0)) = Real.sqrt q • (m 1 0 + m 0 1) ∧
      (∀ z, S (T (0,z)) = m z z) ∧ Function.Injective S ∧
      ∀ f : L, (∃ a, S a = f) ↔ ∀ i j : ℤ, f.coeff (i,j) = f.coeff (j,i)) :=
  fun q hq V δ N h1 h2 h3 h4 A _ _ T h5 h6 h7 =>
    Conjectures.Liuxiv.Gl2HeckeMacdonaldSqProof.main_proof q hq V δ N h1 h2 h3 h4 A T h5 h6 h7
