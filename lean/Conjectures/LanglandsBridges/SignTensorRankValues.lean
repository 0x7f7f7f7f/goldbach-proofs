import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private abbrev LevelSet (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

private noncomputable def upLevelMat (R : Type) [CommRing R] (n r : ℕ) :
    Matrix (LevelSet n r) (LevelSet n (r + 1)) R :=
  Matrix.of fun s t => if s.1 ⊆ t.1 then 1 else 0

private lemma levelSet_card (n r : ℕ) : Fintype.card (LevelSet n r) = Nat.choose n r := by
  classical
  have h1 : Fintype.card (LevelSet n r) = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext s
    rw [Finset.mem_powersetCard]
    simp
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma upDown_entry (n r : ℕ) (s1 s2 : LevelSet n r) :
    (upLevelMat ℚ n r * (upLevelMat ℚ n r).transpose) s1 s2 =
      if s1 = s2 then ((n - r : ℕ) : ℚ) else if (s1.1 ∪ s2.1).card = r + 1 then 1 else 0 := by
  classical
  dsimp only [upLevelMat]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hterm : ∀ t : LevelSet n (r + 1), (if s1.1 ⊆ t.1 then (1 : ℚ) else 0) * (if s2.1 ⊆ t.1 then 1 else 0) =
      if s1.1 ⊆ t.1 ∧ s2.1 ⊆ t.1 then 1 else 0 := fun t => by
    by_cases h1 : s1.1 ⊆ t.1 <;> by_cases h2 : s2.1 ⊆ t.1 <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h12 : s1 = s2
  · subst h12
    rw [if_pos rfl]
    have hbij : (Finset.univ \ s1.1).card = (Finset.univ.filter (fun t : LevelSet n (r + 1) => s1.1 ⊆ t.1 ∧ s1.1 ⊆ t.1)).card := by
      apply Finset.card_bij (fun x hx => ⟨insert x s1.1, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, s1.2]⟩)
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert x s1.1, Finset.subset_insert x s1.1⟩
      · intro x hx y hy heq
        have hxns : x ∉ s1.1 := (Finset.mem_sdiff.mp hx).2
        have hval : insert x s1.1 = insert y s1.1 := congrArg Subtype.val heq
        have hx_in : x ∈ insert y s1.1 := by rw [← hval]; exact Finset.mem_insert_self x s1.1
        exact (Finset.mem_insert.mp hx_in).resolve_right hxns
      · intro t ht
        have hsub : s1.1 ⊆ t.1 := (Finset.mem_filter.mp ht).2.1
        have hne : (t.1 \ s1.1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub, t.2, s1.2]; omega)
        obtain ⟨x, hx⟩ := hne
        obtain ⟨hxt, hxns⟩ := Finset.mem_sdiff.mp hx
        refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxns⟩, Subtype.ext ?_⟩
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨hxt, hsub⟩
        · rw [Finset.card_insert_of_notMem hxns, s1.2, t.2]
    rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, s1.2]
  · rw [if_neg h12]
    by_cases hu : (s1.1 ∪ s2.1).card = r + 1
    · rw [if_pos hu]
      have hsing : Finset.univ.filter (fun t : LevelSet n (r + 1) => s1.1 ⊆ t.1 ∧ s2.1 ⊆ t.1) = {⟨s1.1 ∪ s2.1, hu⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          exact Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2) (by rw [t.2, hu])).symm
        · rintro rfl
          exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one]
    · rw [if_neg hu]
      have hemp : Finset.univ.filter (fun t : LevelSet n (r + 1) => s1.1 ⊆ t.1 ∧ s2.1 ⊆ t.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _
        rintro ⟨h1, h2⟩
        have hle : (s1.1 ∪ s2.1).card ≤ r + 1 := by
          rw [← t.2]; exact Finset.card_le_card (Finset.union_subset h1 h2)
        have hlt : r < (s1.1 ∪ s2.1).card := by
          have hne_val : s1.1 ≠ s2.1 := fun h => h12 (Subtype.ext h)
          have hss : s1.1 ⊂ s1.1 ∪ s2.1 := lt_of_le_of_ne Finset.subset_union_left (fun heq => by
            have hsub2 : s2.1 ⊆ s1.1 := heq ▸ Finset.subset_union_right
            exact hne_val (Finset.eq_of_subset_of_card_le hsub2 (by rw [s1.2, s2.2])).symm)
          have hlt' := Finset.card_lt_card hss
          rw [s1.2] at hlt'
          exact hlt'
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma downUp_entry (n r : ℕ) (hr0 : r ≠ 0) (s1 s2 : LevelSet n r) :
    let Uprev : Matrix (LevelSet n (r - 1)) (LevelSet n r) ℚ := Matrix.of fun u s => if u.1 ⊆ s.1 then 1 else 0
    (Uprev.transpose * Uprev) s1 s2 =
      if s1 = s2 then (r : ℚ) else if (s1.1 ∪ s2.1).card = r + 1 then 1 else 0 := by
  classical
  intro Uprev
  dsimp only [Uprev]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hterm : ∀ u : LevelSet n (r - 1), (if u.1 ⊆ s1.1 then (1 : ℚ) else 0) * (if u.1 ⊆ s2.1 then 1 else 0) =
      if u.1 ⊆ s1.1 ∧ u.1 ⊆ s2.1 then 1 else 0 := fun u => by
    by_cases h1 : u.1 ⊆ s1.1 <;> by_cases h2 : u.1 ⊆ s2.1 <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h12 : s1 = s2
  · subst h12
    rw [if_pos rfl]
    have hbij : s1.1.card = (Finset.univ.filter (fun u : LevelSet n (r - 1) => u.1 ⊆ s1.1 ∧ u.1 ⊆ s1.1)).card := by
      apply Finset.card_bij (fun x hx => ⟨s1.1.erase x, by rw [Finset.card_erase_of_mem hx, s1.2]⟩)
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset x s1.1, Finset.erase_subset x s1.1⟩
      · intro x hx y hy heq
        by_contra hxy
        have hval : s1.1.erase x = s1.1.erase y := congrArg Subtype.val heq
        have hx_in : x ∈ s1.1.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
        rw [← hval] at hx_in
        exact (Finset.notMem_erase x s1.1) hx_in
      · intro u hu
        have hsub : u.1 ⊆ s1.1 := (Finset.mem_filter.mp hu).2.1
        have hne : (s1.1 \ u.1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub, s1.2, u.2]; omega)
        obtain ⟨x, hx⟩ := hne
        obtain ⟨hxs, hxnu⟩ := Finset.mem_sdiff.mp hx
        refine ⟨x, hxs, Subtype.ext ?_⟩
        exact (Finset.eq_of_subset_of_card_le (s := u.1) (t := s1.1.erase x)
          (fun y hy => Finset.mem_erase.mpr ⟨fun h => hxnu (h ▸ hy), hsub hy⟩)
          (by rw [Finset.card_erase_of_mem hxs, s1.2, u.2])).symm
    rw [← hbij, s1.2]
  · rw [if_neg h12]
    have hiu : (s1.1 ∪ s2.1).card + (s1.1 ∩ s2.1).card = r + r := by
      rw [Finset.card_union_add_card_inter, s1.2, s2.2]
    have hiff : (s1.1 ∪ s2.1).card = r + 1 ↔ (s1.1 ∩ s2.1).card = r - 1 := by omega
    by_cases hu : (s1.1 ∪ s2.1).card = r + 1
    · rw [if_pos hu]
      have hi : (s1.1 ∩ s2.1).card = r - 1 := hiff.mp hu
      have hsing : Finset.univ.filter (fun u : LevelSet n (r - 1) => u.1 ⊆ s1.1 ∧ u.1 ⊆ s2.1) = {⟨s1.1 ∩ s2.1, hi⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          exact Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.subset_inter h1 h2) (by rw [u.2, hi]))
        · rintro rfl
          exact ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one]
    · rw [if_neg hu]
      have hni : (s1.1 ∩ s2.1).card ≠ r - 1 := fun h => hu (hiff.mpr h)
      have hemp : Finset.univ.filter (fun u : LevelSet n (r - 1) => u.1 ⊆ s1.1 ∧ u.1 ⊆ s2.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _
        rintro ⟨h1, h2⟩
        have hge : r - 1 ≤ (s1.1 ∩ s2.1).card := by
          rw [← u.2]; exact Finset.card_le_card (Finset.subset_inter h1 h2)
        have hlt : (s1.1 ∩ s2.1).card < r := by
          have hne_val : s1.1 ≠ s2.1 := fun h => h12 (Subtype.ext h)
          have hss : s1.1 ∩ s2.1 ⊂ s1.1 := lt_of_le_of_ne Finset.inter_subset_left (fun heq => by
            have hsub1 : s1.1 ⊆ s2.1 := heq ▸ Finset.inter_subset_right
            exact hne_val (Finset.eq_of_subset_of_card_le hsub1 (by rw [s1.2, s2.2])))
          have hlt' := Finset.card_lt_card hss
          rw [s1.2] at hlt'
          exact hlt'
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma upDown_det_isUnit (k : Type) [Field k] [CharZero k] (n r : ℕ) (hr : 2 * r < n) :
    IsUnit (upLevelMat k n r * (upLevelMat k n r).transpose).det := by
  classical
  let Mq : Matrix (LevelSet n r) (LevelSet n r) ℚ := upLevelMat ℚ n r * (upLevelMat ℚ n r).transpose
  have hMq_inj : ∀ v : LevelSet n r → ℚ, Mq.mulVec v = 0 → v = 0 := by
    intro v hv
    have hdot0 : dotProduct v (Mq.mulVec v) = 0 := by rw [hv, dotProduct_zero]
    have hsum_sq : (∑ s : LevelSet n r, v s * v s) = 0 := by
      rcases eq_or_ne r 0 with rfl | hr0
      · have hMq0 : Mq = (n : ℚ) • 1 := by
          ext s1 s2
          have h12 : s1 = s2 := Subtype.ext (by rw [Finset.card_eq_zero.mp s1.2, Finset.card_eq_zero.mp s2.2])
          subst h12
          dsimp only [Mq]
          rw [upDown_entry, if_pos rfl]
          simp
        rw [hMq0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hdot0
        have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp hdot0).resolve_left hn_ne
      · let Uprev : Matrix (LevelSet n (r - 1)) (LevelSet n r) ℚ := Matrix.of fun u s => if u.1 ⊆ s.1 then 1 else 0
        have hMq_split : Mq = Uprev.transpose * Uprev + ((n - 2 * r : ℕ) : ℚ) • 1 := by
          ext s1 s2
          dsimp only [Mq]
          rw [upDown_entry, Matrix.add_apply, downUp_entry n r hr0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases h12 : s1 = s2
          · subst h12
            simp only [ite_true, mul_one]
            have hnat : n - r = r + (n - 2 * r) := by omega
            exact_mod_cast hnat
          · simp [h12]
        rw [hMq_split, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot0
        have hquad : dotProduct v ((Uprev.transpose * Uprev).mulVec v) = ∑ u : LevelSet n (r - 1), Uprev.mulVec v u * Uprev.mulVec v u := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rfl
        rw [hquad] at hdot0
        have hnonneg1 : 0 ≤ ∑ u : LevelSet n (r - 1), Uprev.mulVec v u * Uprev.mulVec v u :=
          Finset.sum_nonneg fun u _ => mul_self_nonneg _
        have hnonneg2 : 0 ≤ dotProduct v v := Finset.sum_nonneg fun s _ => mul_self_nonneg _
        have hpos : (0 : ℚ) < ((n - 2 * r : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hprod0 : ((n - 2 * r : ℕ) : ℚ) * dotProduct v v = 0 := by
          have hge : 0 ≤ ((n - 2 * r : ℕ) : ℚ) * dotProduct v v := mul_nonneg hpos.le hnonneg2
          have hle : ((n - 2 * r : ℕ) : ℚ) * dotProduct v v ≤ 0 := by
            have h := add_le_add_right hnonneg1 (((n - 2 * r : ℕ) : ℚ) * dotProduct v v)
            rw [add_zero, add_comm] at h
            exact h.trans_eq hdot0
          exact le_antisymm hle hge
        exact (mul_eq_zero.mp hprod0).resolve_left hpos.ne'
    funext s
    have hs0 : v s * v s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_self_nonneg (v t))).mp hsum_sq s (Finset.mem_univ s)
    exact mul_self_eq_zero.mp hs0
  have hdet_q : Mq.det ≠ 0 := by
    have hinj : Function.Injective Mq.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      exact hMq_inj
    have hbij : Function.Bijective Mq.mulVecLin :=
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    let e := LinearEquiv.ofBijective Mq.mulVecLin hbij
    let Minv : Matrix (LevelSet n r) (LevelSet n r) ℚ := Matrix.of fun i j => e.symm (Pi.single j 1) i
    have hmul : Mq * Minv = 1 := by
      ext i j
      have h1 : (Mq * Minv) i j = (Mq.mulVec (e.symm (Pi.single j 1))) i := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rfl
      rw [h1]
      change (e (e.symm (Pi.single j 1))) i = (1 : Matrix (LevelSet n r) (LevelSet n r) ℚ) i j
      rw [e.apply_symm_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Pi.single_eq_of_ne hij]
    intro h0
    have hdet1 : (Mq * Minv).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hmap : upLevelMat k n r * (upLevelMat k n r).transpose = Mq.map (Rat.castHom k) := by
    dsimp only [Mq]
    rw [Matrix.map_mul]
    congr 1
    · ext s t; dsimp only [upLevelMat]; simp only [Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    · ext t s; dsimp only [upLevelMat]; simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [hmap]
  have hdet_map : (Mq.map (Rat.castHom k)).det = (Rat.castHom k) Mq.det :=
    ((Rat.castHom k).map_det Mq).symm
  rw [hdet_map]
  exact isUnit_iff_ne_zero.mpr (by simpa using hdet_q)

private lemma upLevelMat_rank (k : Type) [Field k] [CharZero k] (n r : ℕ) (hrn : r < n) :
    (upLevelMat k n r).rank = if 2 * r < n then Nat.choose n r else Nat.choose n (r + 1) := by
  classical
  by_cases hr : 2 * r < n
  · rw [if_pos hr]
    have hu := upDown_det_isUnit k n r hr
    have hsurj : Function.Surjective (upLevelMat k n r).mulVecLin := by
      intro y
      refine ⟨((upLevelMat k n r).transpose * (upLevelMat k n r * (upLevelMat k n r).transpose)⁻¹).mulVec y, ?_⟩
      change (upLevelMat k n r).mulVec (((upLevelMat k n r).transpose * (upLevelMat k n r * (upLevelMat k n r).transpose)⁻¹).mulVec y) = y
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    dsimp only [Matrix.rank]
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, levelSet_card]
  · rw [if_neg hr]
    let r' : ℕ := n - 1 - r
    have hr' : 2 * r' < n := by omega
    have hu := upDown_det_isUnit k n r' hr'
    have hDr'_inj : Function.Injective (upLevelMat k n r').transpose.mulVecLin := by
      intro v1 v2 h12
      have h1 : (upLevelMat k n r' * (upLevelMat k n r').transpose).mulVec v1 =
          (upLevelMat k n r' * (upLevelMat k n r').transpose).mulVec v2 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact congrArg (upLevelMat k n r').mulVec h12
      have h2 := congrArg (upLevelMat k n r' * (upLevelMat k n r').transpose)⁻¹.mulVec h1
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mulVec, Matrix.one_mulVec] at h2
    have hUr_inj : Function.Injective (upLevelMat k n r).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let c1 : LevelSet n (r + 1) ≃ LevelSet n r' :=
        { toFun := fun t => ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]; omega⟩
          invFun := fun t => ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]; omega⟩
          left_inv := fun t => Subtype.ext (compl_compl t.1)
          right_inv := fun t => Subtype.ext (compl_compl t.1) }
      let c2 : LevelSet n r ≃ LevelSet n (r' + 1) :=
        { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega⟩
          invFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega⟩
          left_inv := fun s => Subtype.ext (compl_compl s.1)
          right_inv := fun s => Subtype.ext (compl_compl s.1) }
      have hw0 : (upLevelMat k n r').transpose.mulVecLin (v ∘ c1.symm) = 0 := by
        funext s'
        have hs0 : (upLevelMat k n r).mulVec v (c2.symm s') = 0 := congrFun hv (c2.symm s')
        rw [Pi.zero_apply, ← hs0]
        change ∑ t' : LevelSet n r', (upLevelMat k n r').transpose s' t' * v (c1.symm t') =
          ∑ t : LevelSet n (r + 1), (upLevelMat k n r) (c2.symm s') t * v t
        refine Fintype.sum_equiv c1.symm _ _ fun t' => ?_
        dsimp only [upLevelMat, c1, c2]
        simp only [Matrix.transpose_apply, Matrix.of_apply, Equiv.coe_fn_symm_mk]
        have hiff : t'.1 ⊆ s'.1 ↔ s'.1ᶜ ⊆ t'.1ᶜ := Finset.compl_subset_compl.symm
        by_cases hsub : t'.1 ⊆ s'.1
        · rw [if_pos hsub, if_pos (hiff.mp hsub)]
        · rw [if_neg hsub, if_neg (fun hc => hsub (hiff.mpr hc))]
      have hvc0 : v ∘ c1.symm = 0 := hDr'_inj (hw0.trans (map_zero _).symm)
      funext t
      have := congrFun hvc0 (c1 t)
      simpa using this
    dsimp only [Matrix.rank]
    rw [LinearMap.finrank_range_of_inj hUr_inj, Module.finrank_fintype_fun_eq_card, levelSet_card]

theorem Conjectures.LanglandsBridges.SignTensorRankValues : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ),
      let J : Matrix (Finset (Fin n)) (Finset (Fin n)) k :=
        Matrix.of fun s t => if s ⊆ t then 1 else 0
      let d := fun j : ℕ => ((J - 1) ^ j).rank
      d 0 = 2 ^ n ∧ d 1 = 2 ^ n - Nat.choose n (n / 2) ∧ d n = 1) := by
  classical
  intro k _ _ n J d
  let α := Finset (Fin n)
  have hd0 : d 0 = 2 ^ n := by
    dsimp only [d]
    rw [pow_zero, Matrix.rank_one, Fintype.card_finset, Fintype.card_fin]
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨hd0, ?_, ?_⟩
    · have hJ1 : J - 1 = 0 := by
        ext s t
        have hs : s = ∅ := Subsingleton.elim s ∅
        have ht : t = ∅ := Subsingleton.elim t ∅
        subst hs; subst ht
        simp [J]
      dsimp only [d]
      rw [pow_one, hJ1, Matrix.rank_zero]
      decide
    · exact hd0
  let U : Matrix α α k :=
    Matrix.of fun s t => if s ⊆ t ∧ t.card = s.card + 1 then 1 else 0
  have hU_pow : ∀ m : ℕ, ∀ s t : α,
      (U ^ m) s t = if s ⊆ t ∧ t.card = s.card + m then (m.factorial : k) else 0 := by
    intro m
    induction m with
    | zero =>
      intro s t
      rw [pow_zero, Matrix.one_apply]
      by_cases hst : s = t
      · subst hst; simp
      · have hnot : ¬ (s ⊆ t ∧ t.card = s.card + 0) := by
          rintro ⟨hsub, hcard⟩
          exact hst (Finset.eq_of_subset_of_card_le hsub (by omega))
        rw [if_neg hst, if_neg hnot]
    | succ m ih =>
      intro s t
      rw [pow_succ, Matrix.mul_apply]
      have hterm : ∀ u : α, (U ^ m) s u * U u t =
          if s ⊆ u ∧ u ⊆ t ∧ u.card = s.card + m ∧ t.card = s.card + (m + 1) then (m.factorial : k) else 0 := by
        intro u
        rw [ih s u]
        dsimp only [U]
        simp only [Matrix.of_apply]
        by_cases h1 : s ⊆ u ∧ u.card = s.card + m
        · by_cases h2 : u ⊆ t ∧ t.card = u.card + 1
          · have h12 : s ⊆ u ∧ u ⊆ t ∧ u.card = s.card + m ∧ t.card = s.card + (m + 1) :=
              ⟨h1.1, h2.1, h1.2, by omega⟩
            rw [if_pos h1, if_pos h2, if_pos h12, mul_one]
          · have hnot : ¬ (s ⊆ u ∧ u ⊆ t ∧ u.card = s.card + m ∧ t.card = s.card + (m + 1)) := by
              rintro ⟨_, h2a, _, h2b⟩; exact h2 ⟨h2a, by omega⟩
            rw [if_pos h1, if_neg h2, if_neg hnot, mul_zero]
        · have hnot : ¬ (s ⊆ u ∧ u ⊆ t ∧ u.card = s.card + m ∧ t.card = s.card + (m + 1)) := by
            rintro ⟨h1a, _, h1b, _⟩; exact h1 ⟨h1a, h1b⟩
          rw [if_neg h1, if_neg hnot, zero_mul]
      rw [Finset.sum_congr rfl fun u _ => hterm u]
      by_cases hst : s ⊆ t ∧ t.card = s.card + (m + 1)
      · rw [if_pos hst, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun u : α => s ⊆ u ∧ u ⊆ t ∧ u.card = s.card + m ∧ t.card = s.card + (m + 1))).card = m + 1 := by
          have hbij : (t \ s).card = (Finset.univ.filter (fun u : α => s ⊆ u ∧ u ⊆ t ∧ u.card = s.card + m ∧ t.card = s.card + (m + 1))).card := by
            apply Finset.card_bij (fun x _ => t.erase x)
            · intro x hx
              obtain ⟨hxt, hxns⟩ := Finset.mem_sdiff.mp hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.erase_subset x t, ?_, hst.2⟩
              · intro y hy
                exact Finset.mem_erase.mpr ⟨fun h => hxns (h ▸ hy), hst.1 hy⟩
              · rw [Finset.card_erase_of_mem hxt]; omega
            · intro x hx y hy heq
              obtain ⟨hxt, _⟩ := Finset.mem_sdiff.mp hx
              by_contra hxy
              have hx_in : x ∈ t.erase y := Finset.mem_erase.mpr ⟨hxy, hxt⟩
              rw [← heq] at hx_in
              exact (Finset.notMem_erase x t) hx_in
            · intro u hu
              obtain ⟨_, hsu, hut, hucard, _⟩ := Finset.mem_filter.mp hu
              have hne : (t \ u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hut]; omega)
              obtain ⟨x, hx⟩ := hne
              obtain ⟨hxt, hxnu⟩ := Finset.mem_sdiff.mp hx
              have hxns : x ∉ s := fun h => hxnu (hsu h)
              refine ⟨x, Finset.mem_sdiff.mpr ⟨hxt, hxns⟩, ?_⟩
              exact (Finset.eq_of_subset_of_card_le (s := u) (t := t.erase x)
                (fun y hy => Finset.mem_erase.mpr ⟨fun h => hxnu (h ▸ hy), hut hy⟩)
                (by rw [Finset.card_erase_of_mem hxt]; omega)).symm
          rw [← hbij, Finset.card_sdiff_of_subset hst.1]
          omega
        rw [Finset.sum_const, hfilt, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      · rw [if_neg hst]
        apply Finset.sum_eq_zero
        intro u _
        rw [if_neg]
        rintro ⟨h1, h2, -, h4⟩
        exact hst ⟨h1.trans h2, h4⟩
  have hU_nil : U ^ (n + 1) = 0 := by
    ext s t
    rw [hU_pow, Matrix.zero_apply, if_neg]
    rintro ⟨_, hc⟩
    have hle : t.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ t
    omega
  let P : Matrix α α k := ∑ j ∈ Finset.range n, (((j + 1).factorial : k)⁻¹) • U ^ j
  have hUP : J - 1 = U * P := by
    ext s t
    have hfac_ne : ∀ m : ℕ, (m.factorial : k) ≠ 0 := fun m => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmul : (U * P) s t = ∑ j ∈ Finset.range n, (((j + 1).factorial : k)⁻¹) * (U ^ (j + 1)) s t := by
      dsimp only [P]
      rw [Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← pow_succ']
    rw [hmul]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, J]
    by_cases hst : s ⊆ t
    · by_cases heq : s = t
      · subst heq
        simp only [hst, ite_true, sub_self]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [hU_pow, if_neg (by rintro ⟨_, hc⟩; omega), mul_zero]
      · have hlt : s.card < t.card := Finset.card_lt_card (lt_of_le_of_ne hst heq)
        have hle_n : t.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ t
        have hj0 : t.card - s.card - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        simp only [hst, heq, ite_true, ite_false, sub_zero]
        symm
        rw [Finset.sum_eq_single (t.card - s.card - 1)]
        · rw [hU_pow, if_pos ⟨hst, by omega⟩, inv_mul_cancel₀ (hfac_ne _)]
        · intro j _ hjne
          rw [hU_pow, if_neg (by rintro ⟨_, hc⟩; omega), mul_zero]
        · intro h; exact absurd hj0 h
    · have hne : s ≠ t := fun h => hst (h ▸ le_refl s)
      simp only [hst, hne, ite_false, sub_zero]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [hU_pow, if_neg (by rintro ⟨h, _⟩; exact hst h), mul_zero]
  have hUP_comm : Commute U P := by
    dsimp only [P]
    rw [Commute, SemiconjBy, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
  have hP_unit : IsUnit P := by
    let Q : Matrix α α k := ∑ j ∈ Finset.Ico 1 n, (((j + 1).factorial : k)⁻¹) • U ^ j
    have hP_eq : P = 1 + Q := by
      dsimp only [P, Q]
      have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero]
      simp
    let R : Matrix α α k := ∑ j ∈ Finset.Ico 1 n, (((j + 1).factorial : k)⁻¹) • U ^ (j - 1)
    have hQ_eq : Q = U * R := by
      dsimp only [Q, R]
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [Matrix.mul_smul, ← pow_succ', show j - 1 + 1 = j by omega]
    have hUR : Commute U R := by
      dsimp only [R]
      rw [Commute, SemiconjBy, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
    have hQ_nil : Q ^ (n + 1) = 0 := by
      rw [hQ_eq, hUR.mul_pow, hU_nil, zero_mul]
    let Pinv : Matrix α α k := ∑ i ∈ Finset.range (n + 1), (-Q) ^ i
    have hmul1 : P * Pinv = 1 := by
      rw [hP_eq]
      dsimp only [Pinv]
      have h1 : (1 - (-Q)) * ∑ i ∈ Finset.range (n + 1), (-Q) ^ i = 1 - (-Q) ^ (n + 1) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hshift : (∑ i ∈ Finset.range (n + 1), (-Q) * (-Q) ^ i) = ∑ i ∈ Finset.range (n + 1), (-Q) ^ (i + 1) :=
          Finset.sum_congr rfl fun i _ => (pow_succ' (-Q) i).symm
        rw [hshift, ← Finset.sum_sub_distrib]
        simpa using Finset.sum_range_sub' (fun i => (-Q) ^ i) (n + 1)
      rw [sub_neg_eq_add] at h1
      rw [h1, neg_pow, hQ_nil, mul_zero, sub_zero]
    have hmul2 : Pinv * P = 1 := by
      have hcommQ : Commute P Pinv := by
        rw [hP_eq]; dsimp only [Pinv]
        rw [Commute, SemiconjBy]
        rw [add_mul, mul_add, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (((Commute.refl Q).neg_right).pow_right i).eq
      rw [← hcommQ.eq, hmul1]
    exact ⟨⟨P, Pinv, hmul1, hmul2⟩, rfl⟩
  have hrank_mul_unit : ∀ (A B : Matrix α α k), IsUnit B → (A * B).rank = A.rank := by
    intro A B hB
    obtain ⟨u, rfl⟩ := hB
    dsimp only [Matrix.rank]
    rw [Matrix.mulVecLin_mul]
    have hsurj : Function.Surjective (Matrix.mulVecLin (u : Matrix α α k)) := by
      intro y
      refine ⟨(↑u⁻¹ : Matrix α α k).mulVec y, ?_⟩
      change (u : Matrix α α k).mulVec ((↑u⁻¹ : Matrix α α k).mulVec y) = y
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hdn : d n = 1 := by
    dsimp only [d]
    rw [hUP, hUP_comm.mul_pow, hrank_mul_unit _ _ (hP_unit.pow n)]
    have hUn_entry : ∀ s t : α, (U ^ n) s t = if s = ∅ ∧ t = Finset.univ then (n.factorial : k) else 0 := by
      intro s t
      rw [hU_pow]
      have hiff : (s ⊆ t ∧ t.card = s.card + n) ↔ (s = ∅ ∧ t = Finset.univ) := by
        constructor
        · rintro ⟨_, hc⟩
          have hle : t.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ t
          have hs0 : s.card = 0 := by omega
          have ht : t.card = n := by omega
          exact ⟨Finset.card_eq_zero.mp hs0, Finset.eq_univ_of_card t (by simpa [Fintype.card_fin] using ht)⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨Finset.empty_subset _, by simp [Fintype.card_fin]⟩
      simp [hiff]
    have hrange : LinearMap.range (U ^ n).mulVecLin = Submodule.span k {(Pi.single (∅ : α) (1 : k) : α → k)} := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : (U ^ n).mulVecLin v = ((n.factorial : k) * v Finset.univ) • (Pi.single (∅ : α) (1 : k) : α → k) := by
          funext s
          change ∑ t : α, (U ^ n) s t * v t = _
          simp only [hUn_entry]
          by_cases hs : s = ∅
          · subst hs
            rw [Finset.sum_eq_single Finset.univ]
            · simp
            · intro t _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hs]
        rw [hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨((n.factorial : k)⁻¹) • Pi.single (Finset.univ : α) (1 : k), ?_⟩
        funext s
        change ∑ t : α, (U ^ n) s t * _ = _
        simp only [hUn_entry]
        by_cases hs : s = ∅
        · subst hs
          rw [Finset.sum_eq_single Finset.univ]
          · simp [mul_inv_cancel₀ (Nat.cast_ne_zero (R := k).mpr (Nat.factorial_ne_zero n))]
          · intro t _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hs]
    dsimp only [Matrix.rank]
    rw [hrange]
    have hne : (Pi.single (∅ : α) (1 : k) : α → k) ≠ 0 := by
      intro h
      have := congrFun h ∅
      simp at this
    exact finrank_span_singleton hne
  have hd1 : d 1 = 2 ^ n - Nat.choose n (n / 2) := by
    dsimp only [d]
    rw [pow_one, hUP, hrank_mul_unit _ _ hP_unit]
    let Φ : LinearMap.range U.mulVecLin →ₗ[k] (∀ r : Fin n, LinearMap.range (upLevelMat k n r.val).mulVecLin) :=
      { toFun := fun y r =>
          ⟨fun s => y.1 s.1, by
            obtain ⟨v, hv⟩ := y.2
            refine ⟨fun t => v t.1, ?_⟩
            funext s
            have hvs := congrFun hv s.1
            rw [← hvs]
            change ∑ t : LevelSet n (r.val + 1), (upLevelMat k n r.val) s t * v t.1 = ∑ t : α, U s.1 t * v t
            symm
            rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : α => t.card = r.val + 1)) (Finset.subset_univ _)]
            · refine Finset.sum_bij (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
              · intro t _; exact Finset.mem_univ _
              · intro t1 _ t2 _ h; exact congrArg Subtype.val h
              · intro t _; exact ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
              · intro t ht
                have htc : t.card = r.val + 1 := (Finset.mem_filter.mp ht).2
                dsimp only [U, upLevelMat]
                simp only [Matrix.of_apply, s.2, htc, and_true]
            · intro t _ hnt
              have hne : t.card ≠ r.val + 1 := by simpa using hnt
              dsimp only [U]
              simp [Matrix.of_apply, s.2, hne]⟩
        map_add' := fun y1 y2 => by ext r s; rfl
        map_smul' := fun c y => by ext r s; rfl }
    have hΦ_bij : Function.Bijective Φ := by
      constructor
      · intro y1 y2 h12
        apply Subtype.ext
        funext s
        have hle : s.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ s
        by_cases hlt : s.card < n
        · have := congrArg (fun f => (f ⟨s.card, hlt⟩).1 ⟨s, rfl⟩) h12
          exact this
        · have hsn : s.card = n := by omega
          have h0 : ∀ y ∈ LinearMap.range U.mulVecLin, y s = 0 := by
            rintro _ ⟨v, rfl⟩
            change ∑ t : α, U s t * v t = 0
            apply Finset.sum_eq_zero
            intro t _
            dsimp only [U]
            have htl : t.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ t
            rw [Matrix.of_apply, if_neg (by omega), zero_mul]
          rw [h0 y1.1 y1.2, h0 y2.1 y2.2]
      · intro f
        choose w hw using fun r : Fin n => (f r).2
        let v : α → k := fun t =>
          if h : 0 < t.card then
            if h2 : t.card - 1 < n then w ⟨t.card - 1, h2⟩ ⟨t, by dsimp; omega⟩ else 0
          else 0
        refine ⟨⟨U.mulVecLin v, ⟨v, rfl⟩⟩, ?_⟩
        funext r
        apply Subtype.ext
        funext s
        rw [← congrFun (hw r) s]
        change ∑ t : α, U s.1 t * v t = ∑ t : LevelSet n (r.val + 1), (upLevelMat k n r.val) s t * w r t
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : α => t.card = r.val + 1)) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_univ _
          · intro t1 _ t2 _ h; exact congrArg Subtype.val h
          · intro t _; exact ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
          · intro t ht
            have htc : t.card = r.val + 1 := (Finset.mem_filter.mp ht).2
            have hpos : 0 < t.card := by omega
            have hlt : t.card - 1 < n := by omega
            dsimp only [U, upLevelMat, v]
            rw [dif_pos hpos, dif_pos hlt]
            simp only [Matrix.of_apply, s.2, htc, and_true]
            congr 1
            cases r with | mk rv hrv =>
              have hrv_eq : t.card - 1 = rv := by dsimp at htc; omega
              subst hrv_eq
              rfl
        · intro t _ hnt
          have hne : t.card ≠ r.val + 1 := by simpa using hnt
          dsimp only [U]
          simp [Matrix.of_apply, s.2, hne]
    have hU_rank : U.rank = ∑ r : Fin n, (upLevelMat k n r.val).rank := by
      dsimp only [Matrix.rank]
      rw [(LinearEquiv.ofBijective Φ hΦ_bij).finrank_eq, Module.finrank_pi_fintype]
    rw [hU_rank]
    have hsum_eq : (∑ r : Fin n, (upLevelMat k n r.val).rank) =
        ∑ r ∈ Finset.range n, (if r < n / 2 then Nat.choose n r else Nat.choose n (r + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [upLevelMat_rank k n r.val r.isLt]
      by_cases hlt : r.val < n / 2
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg hlt]
        by_cases h2 : 2 * r.val < n
        · rw [if_pos h2]
          have hreq : n - r.val = r.val + 1 := by omega
          rw [← Nat.choose_symm (by omega : r.val ≤ n), hreq]
        · rw [if_neg h2]
    rw [hsum_eq]
    have hsplit : Finset.range n = Finset.range (n / 2) ∪ Finset.Ico (n / 2) n := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (n / 2)) (Finset.Ico (n / 2) n) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hsum1 : (∑ r ∈ Finset.range n, (if r < n / 2 then Nat.choose n r else Nat.choose n (r + 1))) + Nat.choose n (n / 2) = 2 ^ n := by
      rw [hsplit, Finset.sum_union hdj]
      have ha : ∑ r ∈ Finset.range (n / 2), (if r < n / 2 then Nat.choose n r else Nat.choose n (r + 1)) =
          ∑ r ∈ Finset.range (n / 2), Nat.choose n r :=
        Finset.sum_congr rfl fun r hr => if_pos (Finset.mem_range.mp hr)
      have hb : ∑ r ∈ Finset.Ico (n / 2) n, (if r < n / 2 then Nat.choose n r else Nat.choose n (r + 1)) =
          ∑ r ∈ Finset.Ico (n / 2 + 1) (n + 1), Nat.choose n r := by
        calc ∑ r ∈ Finset.Ico (n / 2) n, (if r < n / 2 then Nat.choose n r else Nat.choose n (r + 1))
            = ∑ r ∈ Finset.Ico (n / 2) n, Nat.choose n (r + 1) :=
              Finset.sum_congr rfl fun r hr => if_neg (by have := (Finset.mem_Ico.mp hr).1; omega)
          _ = ∑ r ∈ Finset.Ico (n / 2 + 1) (n + 1), Nat.choose n r := by
              refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
              · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
              · intro r1 _ r2 _ h; omega
              · intro r hr; simp only [Finset.mem_Ico] at hr; exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro r _; rfl
      rw [ha, hb]
      have htot := Nat.sum_range_choose n
      have hfull : Finset.range (n + 1) = insert (n / 2) (Finset.range (n / 2) ∪ Finset.Ico (n / 2 + 1) (n + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
      have hnotmem : n / 2 ∉ Finset.range (n / 2) ∪ Finset.Ico (n / 2 + 1) (n + 1) := by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdj2 : Disjoint (Finset.range (n / 2)) (Finset.Ico (n / 2 + 1) (n + 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hfull, Finset.sum_insert hnotmem, Finset.sum_union hdj2] at htot
      omega
    omega
  exact ⟨hd0, hd1, hdn⟩
