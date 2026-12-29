import Conjectures.EdgePublic.TothAdditiveCorrelation.SnSpectrum1

namespace TothAddCorrProof
noncomputable section
open scoped Classical

lemma ss_sum_orbit_card_eq {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (x₀ : α) (k : ℕ) (hk1 : 1 ≤ k) (_hk2 : k ≤ Fintype.card α) (φ : Multiset ℕ → R) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => (ss_orbit σ x₀).card = k),
        φ (ss_orbitSizes σ) =
      (Fintype.card α - 1).descFactorial (k - 1) •
        ∑ τ : Equiv.Perm (Fin (Fintype.card α - k)), φ (k ::ₘ ss_orbitSizes τ) := by
  let T1 := Fin (k - 1) ↪ {y : α // y ≠ x₀}
  let S : T1 → Finset α := fun f => insert x₀ (Finset.univ.image fun i : Fin (k - 1) => (f i).1)
  have hS_card : ∀ f : T1, (S f).card = k := by
    intro f
    have hx₀_not : x₀ ∉ Finset.univ.image (fun i : Fin (k - 1) => (f i).1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i; exact (f i).2
    rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_image_of_injective _ (fun i j h => f.injective (Subtype.ext h)),
      Finset.card_fin]
    omega
  let fwd : {σ : Equiv.Perm α // (ss_orbit σ x₀).card = k} →
      Σ f : T1, Equiv.Perm {y : α // y ∉ S f} := fun ⟨σ, hσ⟩ =>
    let f : T1 := ⟨fun i => ⟨(σ ^ (i.val + 1)) x₀, by
        intro h
        have := (ss_pow_orbit_eq_iff σ x₀ (a := i.val + 1) (b := 0) (by omega) (by omega)).mp
          (by simpa using h)
        omega⟩,
      fun i j h => by
        have hval : (σ ^ (i.val + 1)) x₀ = (σ ^ (j.val + 1)) x₀ := congr_arg Subtype.val h
        have := (ss_pow_orbit_eq_iff σ x₀ (a := i.val + 1) (b := j.val + 1) (by omega) (by omega)).mp hval
        exact Fin.ext (by omega)⟩
    have hSf : S f = ss_orbit σ x₀ := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hσ, hS_card f])
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with hyx | ⟨i, rfl⟩
      · rw [hyx]; exact ss_self_mem_orbit σ x₀
      · exact ss_pow_mem_orbit σ x₀ (i.val + 1)
    let τ : Equiv.Perm {y : α // y ∉ S f} := σ.subtypePerm fun y => by
      rw [hSf]; simp only [ss_mem_orbit, Equiv.Perm.sameCycle_apply_right]
    ⟨f, τ⟩
  let bwd_list : T1 → List α := fun f => x₀ :: List.ofFn (fun i : Fin (k - 1) => (f i).1)
  have hbwd_nodup : ∀ f : T1, (bwd_list f).Nodup := by
    intro f
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_ofFn, not_exists]
      intro i; exact (f i).2
    · rw [List.nodup_ofFn]
      intro i j h; exact f.injective (Subtype.ext h)
  have hbwd_len : ∀ f : T1, (bwd_list f).length = k := by
    intro f; simp only [bwd_list, List.length_cons, List.length_ofFn]; omega
  have hbwd_toFinset : ∀ f : T1, (bwd_list f).toFinset = S f := by
    intro f
    ext y
    simp only [bwd_list, S, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
      List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
  let bwd : (Σ f : T1, Equiv.Perm {y : α // y ∉ S f}) →
      {σ : Equiv.Perm α // (ss_orbit σ x₀).card = k} := fun ⟨f, τ⟩ =>
    let c : Equiv.Perm α := (bwd_list f).formPerm
    let σ : Equiv.Perm α := c * Equiv.Perm.ofSubtype τ
    have hc_outside : ∀ y, y ∉ S f → c y = y := fun y hy =>
      List.formPerm_apply_of_notMem (by rwa [← List.mem_toFinset, hbwd_toFinset])
    have hτ_inside : ∀ y, y ∈ S f → Equiv.Perm.ofSubtype τ y = y := fun y hy =>
      Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hy)
    have hσ_inside : ∀ y ∈ S f, σ y = c y := fun y hy => by
      simp only [σ, Equiv.Perm.mul_apply, hτ_inside y hy]
    have hσ_pow_x₀ : ∀ m : ℕ, (σ ^ m) x₀ = (c ^ m) x₀ := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
        have hmem : (c ^ m) x₀ ∈ S f := by
          rw [← hbwd_toFinset, List.mem_toFinset]
          have := List.form_perm_zpow_apply_mem_imp_mem (bwd_list f) x₀ (by simp [bwd_list]) (m : ℤ)
          simpa [c] using this
        exact hσ_inside _ hmem
    have horb_x₀ : ss_orbit σ x₀ = S f := by
      ext y
      simp only [ss_mem_orbit]
      constructor
      · intro h
        obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
        rw [hσ_pow_x₀ m] at hm
        rw [← hm, ← hbwd_toFinset, List.mem_toFinset]
        have := List.form_perm_zpow_apply_mem_imp_mem (bwd_list f) x₀ (by simp [bwd_list]) (m : ℤ)
        simpa [c] using this
      · intro hy
        rw [← hbwd_toFinset, List.mem_toFinset] at hy
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
        refine ⟨(idx : ℤ), ?_⟩
        simp only [zpow_natCast, hσ_pow_x₀]
        have hget := List.formPerm_pow_apply_getElem (bwd_list f) (hbwd_nodup f) idx 0 (by simp [bwd_list])
        simp only [zero_add, Nat.mod_eq_of_lt hidx] at hget
        simpa [c, bwd_list] using hget
    ⟨σ, by rw [horb_x₀, hS_card f]⟩
  have hleft : ∀ p : {σ : Equiv.Perm α // (ss_orbit σ x₀).card = k}, bwd (fwd p) = p := by
    rintro ⟨σ, hσ⟩
    apply Subtype.ext
    ext y
    set f := (fwd ⟨σ, hσ⟩).1
    have hf_apply : ∀ i : Fin (k - 1), (f i).1 = (σ ^ (i.val + 1)) x₀ := fun _ => rfl
    have hSf : S f = ss_orbit σ x₀ := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hσ, hS_card f])
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with hzx | ⟨i, rfl⟩
      · rw [hzx]; exact ss_self_mem_orbit σ x₀
      · rw [hf_apply]; exact ss_pow_mem_orbit σ x₀ (i.val + 1)
    by_cases hy : y ∈ S f
    · have hτy : Equiv.Perm.ofSubtype (fwd ⟨σ, hσ⟩).2 y = y :=
        Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using hy)
      change (bwd_list f).formPerm (Equiv.Perm.ofSubtype (fwd ⟨σ, hσ⟩).2 y) = σ y
      rw [hτy]
      rw [hSf, ss_orbit_eq_image_range, hσ] at hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      simp only [Finset.mem_range] at hm
      have hget_m : (bwd_list f)[m]'(by rw [hbwd_len]; exact hm) = (σ ^ m) x₀ := by
        cases m with
        | zero => simp [bwd_list]
        | succ m' =>
          simp only [bwd_list, List.getElem_cons_succ, List.getElem_ofFn]
          exact hf_apply ⟨m', by omega⟩
      have hform := List.formPerm_apply_getElem (bwd_list f) (hbwd_nodup f) m (by rw [hbwd_len]; exact hm)
      rw [hget_m] at hform
      rw [hform]
      by_cases hm1 : m + 1 < k
      · have hmod : (m + 1) % (bwd_list f).length = m + 1 := by rw [hbwd_len]; exact Nat.mod_eq_of_lt hm1
        have hget_next : (bwd_list f)[(m + 1) % (bwd_list f).length]'(Nat.mod_lt _ (by rw [hbwd_len]; omega)) =
            (σ ^ (m + 1)) x₀ := by
          simp only [hmod, bwd_list, List.getElem_cons_succ, List.getElem_ofFn]
          exact hf_apply ⟨m, by omega⟩
        rw [hget_next, pow_succ', Equiv.Perm.mul_apply]
      · have hmk : m + 1 = k := by omega
        have hmod : (m + 1) % (bwd_list f).length = 0 := by rw [hbwd_len, hmk, Nat.mod_self]
        have hget_0 : (bwd_list f)[(m + 1) % (bwd_list f).length]'(Nat.mod_lt _ (by rw [hbwd_len]; omega)) = x₀ := by
          simp only [hmod, bwd_list, List.getElem_cons_zero]
        rw [hget_0]
        have : σ ((σ ^ m) x₀) = (σ ^ k) x₀ := by rw [← Equiv.Perm.mul_apply, ← pow_succ', hmk]
        rw [this, ← hσ, ss_pow_card_orbit_apply]
    · change (bwd_list f).formPerm (Equiv.Perm.ofSubtype (fwd ⟨σ, hσ⟩).2 y) = σ y
      have hsub : Equiv.Perm.ofSubtype (fwd ⟨σ, hσ⟩).2 y = σ y := by
        rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ∉ S f) (fwd ⟨σ, hσ⟩).2 hy]
        rfl
      rw [hsub]
      have hσy_not : σ y ∉ S f := by
        rw [hSf] at hy ⊢; simpa [ss_mem_orbit] using hy
      exact List.formPerm_apply_of_notMem (l := bwd_list f)
        (by rwa [← List.mem_toFinset, hbwd_toFinset])
  have hright : ∀ q : Σ f : T1, Equiv.Perm {y : α // y ∉ S f}, fwd (bwd q) = q := by
    rintro ⟨f, τ⟩
    have hf_eq : (fwd (bwd ⟨f, τ⟩)).1 = f := by
      ext i
      change ((bwd ⟨f, τ⟩).1 ^ (i.val + 1)) x₀ = (f i).1
      set c := (bwd_list f).formPerm
      have hpow : ∀ m : ℕ, ((bwd ⟨f, τ⟩).1 ^ m) x₀ = (c ^ m) x₀ := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
          have hmem : (c ^ m) x₀ ∈ S f := by
            rw [← hbwd_toFinset, List.mem_toFinset]
            have := List.form_perm_zpow_apply_mem_imp_mem (bwd_list f) x₀ (by simp [bwd_list]) (m : ℤ)
            simpa [c] using this
          change c (Equiv.Perm.ofSubtype τ ((c ^ m) x₀)) = c ((c ^ m) x₀)
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hmem)]
      rw [hpow (i.val + 1)]
      have hget := List.formPerm_pow_apply_getElem (bwd_list f) (hbwd_nodup f) (i.val + 1) 0 (by simp [bwd_list])
      have hlt : i.val + 1 < (bwd_list f).length := by rw [hbwd_len]; omega
      simp only [zero_add, Nat.mod_eq_of_lt hlt, bwd_list, List.getElem_cons_zero,
        List.getElem_cons_succ, List.getElem_ofFn] at hget
      exact hget
    have hτ_heq : HEq (fwd (bwd ⟨f, τ⟩)).2 τ := by
      have hgen : ∀ (f' : T1) (h : f' = f) (g : Equiv.Perm {y : α // y ∉ S f'}),
          (∀ y (hy : y ∉ S f), (g ⟨y, h.symm ▸ hy⟩).1 = (τ ⟨y, hy⟩).1) → HEq g τ := by
        rintro _ rfl g hg
        rw [heq_eq_eq]
        ext ⟨y, hy⟩
        exact hg y hy
      refine hgen _ hf_eq _ fun y hy => ?_
      change (bwd ⟨f, τ⟩).1 y = (τ ⟨y, hy⟩).1
      change (bwd_list f).formPerm (Equiv.Perm.ofSubtype τ y) = (τ ⟨y, hy⟩).1
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ hy]
      exact List.formPerm_apply_of_notMem (by
        rw [← List.mem_toFinset, hbwd_toFinset]; exact (τ ⟨y, hy⟩).2)
    exact Sigma.ext hf_eq hτ_heq
  have horbitSizes_bwd : ∀ (f : T1) (τ : Equiv.Perm {y : α // y ∉ S f}),
      ss_orbitSizes (bwd ⟨f, τ⟩).1 = k ::ₘ ss_orbitSizes τ := by
    intro f τ
    set σ := (bwd ⟨f, τ⟩).1
    set c := (bwd_list f).formPerm
    have hσ_outside : ∀ y (hy : y ∉ S f), σ y = (τ ⟨y, hy⟩).1 := fun y hy => by
      change c (Equiv.Perm.ofSubtype τ y) = (τ ⟨y, hy⟩).1
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ hy]
      exact List.formPerm_apply_of_notMem (by
        rw [← List.mem_toFinset, hbwd_toFinset]; exact (τ ⟨y, hy⟩).2)
    have hσ_pow_out : ∀ (y : {z : α // z ∉ S f}) (m : ℕ), (σ ^ m) y.1 = ((τ ^ m) y).1 := by
      intro y m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
        exact hσ_outside _ ((τ ^ m) y).2
    let valEmb : {y : α // y ∉ S f} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    have horb_out : ∀ y : {z : α // z ∉ S f},
        ss_orbit σ y.1 = (ss_orbit τ y).map valEmb := by
      intro y; ext z
      simp only [ss_mem_orbit, Finset.mem_map, valEmb, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
        rw [hσ_pow_out y m] at hm
        exact ⟨(τ ^ m) y, ⟨(m : ℤ), by simp⟩, hm⟩
      · rintro ⟨w, h, rfl⟩
        obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
        refine ⟨(m : ℤ), ?_⟩
        simp only [zpow_natCast, hσ_pow_out y m, hm]
    have horb_x₀ : ss_orbit σ x₀ = S f := by
      have hcard := (bwd ⟨f, τ⟩).2
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, hS_card f])
      intro z hz
      by_contra hz_not
      have h1 : x₀ ∈ ss_orbit σ z := by
        rw [ss_orbit_eq_of_mem σ hz]; exact ss_self_mem_orbit σ x₀
      rw [horb_out ⟨z, hz_not⟩, Finset.mem_map] at h1
      rcases h1 with ⟨w, _, hw⟩
      have hw' : w.1 = x₀ := hw
      exact w.2 (hw'.symm ▸ Finset.mem_insert_self x₀ _)
    let emb : Finset {y : α // y ∉ S f} ↪ Finset α :=
      ⟨fun O => O.map valEmb, fun O₁ O₂ h => by
        ext w
        have hw := Finset.ext_iff.mp h w.1
        simpa [valEmb] using hw⟩
    have hSf_not : S f ∉ (ss_orbits τ).map emb := by
      intro h
      rcases Finset.mem_map.mp h with ⟨O, _, hO⟩
      have hx : x₀ ∈ O.map valEmb := by
        change x₀ ∈ emb O
        rw [hO]
        exact Finset.mem_insert_self x₀ _
      rcases Finset.mem_map.mp hx with ⟨w, _, hw⟩
      have hw' : w.1 = x₀ := hw
      exact w.2 (hw'.symm ▸ Finset.mem_insert_self x₀ _)
    have horbits_eq : ss_orbits σ = insert (S f) ((ss_orbits τ).map emb) := by
      ext O
      simp only [ss_orbits, Finset.mem_insert, Finset.mem_map, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨y, rfl⟩
        by_cases hy : y ∈ S f
        · left; rw [← horb_x₀] at hy ⊢; exact ss_orbit_eq_of_mem σ hy
        · right; exact ⟨ss_orbit τ ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, (horb_out ⟨y, hy⟩).symm⟩
      · rintro (rfl | ⟨O', ⟨y, rfl⟩, rfl⟩)
        · exact ⟨x₀, horb_x₀⟩
        · exact ⟨y.1, horb_out y⟩
    simp only [ss_orbitSizes, horbits_eq, Finset.insert_val_of_notMem hSf_not,
      Multiset.map_cons, hS_card f, Finset.map_val, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun O _ => ?_
    exact Finset.card_map valEmb
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => (ss_orbit σ x₀).card = k),
        φ (ss_orbitSizes σ) =
      ∑ q : (Σ f : T1, Equiv.Perm {y : α // y ∉ S f}), φ (ss_orbitSizes (bwd q).1) := by
    have hsub : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => (ss_orbit σ x₀).card = k),
          φ (ss_orbitSizes σ) =
        ∑ p : {σ : Equiv.Perm α // (ss_orbit σ x₀).card = k}, φ (ss_orbitSizes p.1) :=
      Finset.sum_subtype (Finset.univ.filter fun σ : Equiv.Perm α => (ss_orbit σ x₀).card = k)
        (p := fun σ => (ss_orbit σ x₀).card = k) (fun σ => by simp) (fun σ => φ (ss_orbitSizes σ))
    rw [hsub]
    let e_bij : {σ : Equiv.Perm α // (ss_orbit σ x₀).card = k} ≃
        (Σ f : T1, Equiv.Perm {y : α // y ∉ S f}) :=
      ⟨fwd, bwd, hleft, hright⟩
    refine Fintype.sum_equiv e_bij _ _ fun p => ?_
    change φ (ss_orbitSizes p.1) = φ (ss_orbitSizes (bwd (fwd p)).1)
    rw [hleft p]
  rw [hbij, Fintype.sum_sigma]
  have hinner : ∀ f : T1,
      ∑ τ : Equiv.Perm {y : α // y ∉ S f}, φ (ss_orbitSizes (bwd ⟨f, τ⟩).1) =
        ∑ τ : Equiv.Perm (Fin (Fintype.card α - k)), φ (k ::ₘ ss_orbitSizes τ) := by
    intro f
    have hcard : Fintype.card {y : α // y ∉ S f} = Fintype.card α - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hS_card f]
    let e := Fintype.equivFinOfCardEq hcard
    refine Fintype.sum_equiv e.permCongr _ _ fun τ => ?_
    rw [horbitSizes_bwd f τ, ss_orbitSizes_permCongr e τ]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard_neq : Fintype.card {y : α // y ≠ x₀} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, show Fintype.card {x : α // x = x₀} = 1 from Fintype.card_unique]
  have hcardT1 : Fintype.card T1 = (Fintype.card α - 1).descFactorial (k - 1) := by
    simp only [T1, Fintype.card_embedding_eq, Fintype.card_fin, hcard_neq]
  rw [hcardT1]

lemma ss_sum_orbit_card_eq_fin {n : ℕ} {R : Type*} [AddCommMonoid R]
    (x₀ : Fin n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) (φ : Multiset ℕ → R) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
        φ (ss_orbitSizes σ) =
      (n - 1).descFactorial (k - 1) •
        ∑ τ : Equiv.Perm (Fin (n - k)), φ (k ::ₘ ss_orbitSizes τ) := by
  have h0 := ss_sum_orbit_card_eq x₀ k hk1 (by simpa using hk2) φ
  rw [h0, Fintype.card_fin]

def ss_Z {R : Type*} [CommRing R] [Algebra ℝ R] (w : ℕ → R) (n : ℕ) : R :=
  ((n.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), ss_cycleProd w σ

lemma ss_Z_zero {R : Type*} [CommRing R] [Algebra ℝ R] (w : ℕ → R) :
    ss_Z w 0 = 1 := by
  simp only [ss_Z, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.sum_singleton]
  simp [ss_cycleProd, ss_orbits]

lemma ss_descFactorial_mul_fact (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ((n - 1).descFactorial (k - 1) : ℝ) * ((n - k).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
  have h : ∀ m j : ℕ, j ≤ m → m.descFactorial j * (m - j).factorial = m.factorial := by
    intro m j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjm
      rw [Nat.descFactorial_succ]
      have hsub : m - j = (m - (j + 1)) + 1 := by omega
      have h1 : (m - j) * (m - (j + 1)).factorial = (m - j).factorial := by
        conv_rhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      calc (m - j) * m.descFactorial j * (m - (j + 1)).factorial
          = m.descFactorial j * ((m - j) * (m - (j + 1)).factorial) := by ring
        _ = m.descFactorial j * (m - j).factorial := by rw [h1]
        _ = m.factorial := ih (by omega)
  have hnat := h (n - 1) (k - 1) (by omega)
  have hsub : (n - 1) - (k - 1) = n - k := by omega
  rw [hsub] at hnat
  exact_mod_cast hnat

lemma ss_sum_orbit_cycleProd {R : Type*} [CommRing R] [Algebra ℝ R]
    {n : ℕ} (x₀ : Fin n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) (w : ℕ → R) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
        ss_cycleProd w σ =
      (((n - 1).factorial : ℝ) • (w k * ss_Z w (n - k))) := by
  have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
        ss_cycleProd w σ =
      (n - 1).descFactorial (k - 1) •
        ∑ τ : Equiv.Perm (Fin (n - k)), ((k ::ₘ ss_orbitSizes τ).map w).prod := by
    have h0 := ss_sum_orbit_card_eq_fin x₀ k hk1 hk2
      (fun M : Multiset ℕ => (M.map w).prod)
    simp only [← ss_cycleProd_eq_orbitSizes] at h0
    exact h0
  have hmap : ∀ τ : Equiv.Perm (Fin (n - k)),
      ((k ::ₘ ss_orbitSizes τ).map w).prod = w k * ss_cycleProd w τ := fun τ => by
    rw [Multiset.map_cons, Multiset.prod_cons, ss_cycleProd_eq_orbitSizes]
  simp_rw [hmap, ← Finset.mul_sum] at h1
  rw [h1, ss_Z]
  have hfact_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc := ss_descFactorial_mul_fact n k hk1 hk2
  rw [nsmul_eq_mul]
  have hmul : (((n - 1).descFactorial (k - 1) : ℕ) : R) =
      (((n - 1).descFactorial (k - 1) : ℝ) • (1 : R)) := by
    rw [Algebra.smul_def, mul_one, map_natCast]
  rw [hmul, smul_mul_assoc, one_mul]
  have hsum_eq : ∑ τ : Equiv.Perm (Fin (n - k)), ss_cycleProd w τ =
      ((n - k).factorial : ℝ) • (((n - k).factorial : ℝ)⁻¹ • ∑ τ : Equiv.Perm (Fin (n - k)), ss_cycleProd w τ) := by
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hfact_ne, one_smul]
  conv_lhs => rw [hsum_eq, mul_smul_comm, ← smul_assoc, smul_eq_mul, hdesc]

lemma ss_Z_rec {R : Type*} [CommRing R] [Algebra ℝ R] (w : ℕ → R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * ss_Z w (n + 1) = ∑ k ∈ Finset.Icc 1 (n + 1), w k * ss_Z w (n + 1 - k) := by
  let x₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have hpart : ∑ σ : Equiv.Perm (Fin (n + 1)), ss_cycleProd w σ =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => (ss_orbit σ x₀).card = k),
          ss_cycleProd w σ := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro σ _
    simp only [Finset.mem_Icc]
    exact ⟨ss_orbit_card_pos σ x₀, by simpa using Finset.card_le_univ (ss_orbit σ x₀)⟩
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => (ss_orbit σ x₀).card = k),
        ss_cycleProd w σ =
      ((n.factorial : ℝ) • (w k * ss_Z w (n + 1 - k))) := fun k hk => by
    simp only [Finset.mem_Icc] at hk
    simpa using ss_sum_orbit_cycleProd x₀ k hk.1 hk.2 w
  rw [ss_Z, hpart, Finset.sum_congr rfl hterm, ← Finset.smul_sum]
  have hn1 : ((n + 1 : ℕ) : R) = ((n + 1 : ℝ) • (1 : R)) := by
    rw [Algebra.smul_def, mul_one, ← Nat.cast_add_one, map_natCast]
  rw [hn1, smul_mul_assoc, one_mul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
  have hfact : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 : (n + 1 : ℝ) * ((n + 1).factorial : ℝ)⁻¹ * (n.factorial : ℝ) = 1 := by
    rw [hfact]; field_simp
  rw [h1, one_smul]

lemma ss_expect_fullCycleCount_mul_cycleProd {R : Type*} [CommRing R] [Algebra ℝ R]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (w : ℕ → R) :
    ((n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
        (ss_fullCycleCount k σ : R) * ss_cycleProd w σ) =
      ((k : ℝ)⁻¹ • (w k * ss_Z w (n - k))) := by
  have hsum : (k : ℝ) • (∑ σ : Equiv.Perm (Fin n), (ss_fullCycleCount k σ : R) * ss_cycleProd w σ) =
      ∑ x₀ : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
        ss_cycleProd w σ := by
    have h1 : ∑ x₀ : Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
          ss_cycleProd w σ =
        ∑ σ : Equiv.Perm (Fin n),
          ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin n => (ss_orbit σ x₀).card = k),
            ss_cycleProd w σ := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_const, ss_sum_card_eq_mul_fullCycleCount k σ, nsmul_eq_mul, Nat.cast_mul,
      mul_assoc, Algebra.smul_def, map_natCast]
  have hterm : ∀ x₀ : Fin n,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
        ss_cycleProd w σ =
      ((n - 1).factorial : ℝ) • (w k * ss_Z w (n - k)) :=
    fun x₀ => ss_sum_orbit_cycleProd x₀ k hk1 hk2 w
  rw [Finset.sum_congr rfl (fun x₀ _ => hterm x₀), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hn_pos : 1 ≤ n := le_trans hk1 hk2
  have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
    rw [Nat.factorial_succ]; push_cast; ring
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hstep := congr_arg (fun z : R => ((k : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) • z) hsum
  rw [← smul_assoc, smul_eq_mul, mul_assoc, mul_comm (n.factorial : ℝ)⁻¹, ← mul_assoc,
    inv_mul_cancel₀ hk_ne, one_mul] at hstep
  rw [hstep]
  have hn_cast : (n : R) * ((n - 1).factorial : ℝ) • (w k * ss_Z w (n - k)) =
      (n.factorial : ℝ) • (w k * ss_Z w (n - k)) := by
    rw [show (n : R) = (n : ℝ) • (1 : R) by rw [Algebra.smul_def, mul_one, map_natCast],
      smul_mul_assoc, one_mul, ← smul_assoc, smul_eq_mul, hfact]
  rw [hn_cast, ← smul_assoc, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfact_ne, mul_one]

lemma ss_expect_fullCycleCount {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    snExpect (n := n) (fun σ => (ss_fullCycleCount k σ : ℝ)) = 1 / (k : ℝ) := by
  have h := ss_expect_fullCycleCount_mul_cycleProd (R := ℝ) (n := n) (k := k) hk1 hk2 (fun _ => (1 : ℝ))
  have hprod : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)), ss_cycleProd (fun _ => (1 : ℝ)) σ = 1 := by
    intro m σ; simp [ss_cycleProd]
  have hZ : ss_Z (fun _ => (1 : ℝ)) (n - k) = 1 := by
    simp only [ss_Z, hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simp only [hprod, mul_one, hZ, smul_eq_mul] at h
  rw [snExpect, div_eq_inv_mul, h, one_div]

lemma ss_expect_fullCycleCount_sq {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    snExpect (n := n) (fun σ => (ss_fullCycleCount k σ : ℝ) ^ 2) =
      1 / (k : ℝ) + if 2 * k ≤ n then 1 / (k : ℝ) ^ 2 else 0 := by
  have hmul_pred : ∑ σ : Equiv.Perm (Fin n),
      ((k * ss_fullCycleCount k σ * (ss_fullCycleCount k σ - 1) : ℕ) : ℝ) =
      ∑ x₀ : Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
          ((ss_fullCycleCount k σ - 1 : ℕ) : ℝ) := by
    have hcomm : ∑ x₀ : Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
          ((ss_fullCycleCount k σ - 1 : ℕ) : ℝ) =
        ∑ σ : Equiv.Perm (Fin n),
          ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin n => (ss_orbit σ x₀).card = k),
            ((ss_fullCycleCount k σ - 1 : ℕ) : ℝ) := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_const, ss_sum_card_eq_mul_fullCycleCount k σ, nsmul_eq_mul]
    push_cast; ring
  have hterm : ∀ x₀ : Fin n,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
        ((ss_fullCycleCount k σ - 1 : ℕ) : ℝ) =
      ((n - 1).descFactorial (k - 1) : ℝ) *
        ∑ τ : Equiv.Perm (Fin (n - k)), (ss_fullCycleCount k τ : ℝ) := by
    intro x₀
    have h : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (ss_orbit σ x₀).card = k),
          ((ss_fullCycleCount k σ - 1 : ℕ) : ℝ) =
        ((n - 1).descFactorial (k - 1) : ℝ) *
          ∑ τ : Equiv.Perm (Fin (n - k)), (((k ::ₘ ss_orbitSizes τ).count k - 1 : ℕ) : ℝ) := by
      have h0 := ss_sum_orbit_card_eq_fin x₀ k hk1 hk2
        (fun M : Multiset ℕ => ((M.count k - 1 : ℕ) : ℝ))
      simpa only [nsmul_eq_mul, ss_fullCycleCount] using h0
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [ss_fullCycleCount, Multiset.count_cons_self]
  rw [Finset.sum_congr rfl (fun x₀ _ => hterm x₀), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hmul_pred
  have hC_sub : ∑ τ : Equiv.Perm (Fin (n - k)), (ss_fullCycleCount k τ : ℝ) =
      ((n - k).factorial : ℝ) * (if 2 * k ≤ n then 1 / (k : ℝ) else 0) := by
    by_cases h2k : 2 * k ≤ n
    · simp only [h2k, ↓reduceIte]
      have hE := ss_expect_fullCycleCount (n := n - k) (k := k) hk1 (by omega)
      rw [snExpect, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at hE
      rw [hE, mul_comm]
    · simp only [h2k, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have h0 : ss_fullCycleCount k τ = 0 := by
        rw [ss_fullCycleCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro O _ hOcard
        have hle : O.card ≤ n - k := by simpa using Finset.card_le_univ O
        omega
      simp only [h0, Nat.cast_zero]
  rw [hC_sub] at hmul_pred
  have hn_pos : 1 ≤ n := le_trans hk1 hk2
  have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
    rw [Nat.factorial_succ]; push_cast; ring
  have hdesc := ss_descFactorial_mul_fact n k hk1 hk2
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hCsq : ∀ σ : Equiv.Perm (Fin n),
      (ss_fullCycleCount k σ : ℝ) ^ 2 =
        (ss_fullCycleCount k σ : ℝ) +
          ((k * ss_fullCycleCount k σ * (ss_fullCycleCount k σ - 1) : ℕ) : ℝ) / (k : ℝ) := by
    intro σ
    cases h : ss_fullCycleCount k σ with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast; field_simp; ring
  rw [snExpect, Finset.sum_congr rfl (fun σ _ => hCsq σ), Finset.sum_add_distrib,
    ← Finset.sum_div, hmul_pred, add_div]
  have hmean := ss_expect_fullCycleCount hk1 hk2
  rw [snExpect] at hmean
  rw [hmean]
  congr 1
  have hrhs : (n : ℝ) * (((n - 1).descFactorial (k - 1) : ℝ) *
      (((n - k).factorial : ℝ) * if 2 * k ≤ n then 1 / (k : ℝ) else 0)) =
      (n.factorial : ℝ) * (if 2 * k ≤ n then 1 / (k : ℝ) else 0) := by
    calc (n : ℝ) * (((n - 1).descFactorial (k - 1) : ℝ) *
          (((n - k).factorial : ℝ) * if 2 * k ≤ n then 1 / (k : ℝ) else 0))
        = (n : ℝ) * (((n - 1).descFactorial (k - 1) : ℝ) * ((n - k).factorial : ℝ)) *
            (if 2 * k ≤ n then 1 / (k : ℝ) else 0) := by ring
      _ = (n : ℝ) * ((n - 1).factorial : ℝ) * (if 2 * k ≤ n then 1 / (k : ℝ) else 0) := by rw [hdesc]
      _ = (n.factorial : ℝ) * (if 2 * k ≤ n then 1 / (k : ℝ) else 0) := by rw [hfact]
  rw [hrhs]
  split_ifs
  · field_simp
  · field_simp; ring

/-! ### Section 5: Convolution algebra, `E[χ] = 0`, `⟨C_k, χ⟩`, and 6-variable super-Cauchy -/

def ss_conv {R : Type*} [CommRing R] (A B : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), A i * B (n - i)

def ss_unitSeq {R : Type*} [CommRing R] (n : ℕ) : R := if n = 0 then 1 else 0
def ss_geomSeq {R : Type*} [CommRing R] (α : R) (n : ℕ) : R := α ^ n
def ss_linSeq {R : Type*} [CommRing R] (α : R) (n : ℕ) : R :=
  if n = 0 then 1 else if n = 1 then -α else 0
def ss_shiftSeq {R : Type*} [CommRing R] (A : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else A (n - 1)

lemma ss_conv_comm {R : Type*} [CommRing R] (A B : ℕ → R) :
    ss_conv A B = ss_conv B A := by
  funext n; simp only [ss_conv]
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj; refine ⟨n - j, ?_, ?_⟩ <;> (simp only [Finset.mem_range] at hj ⊢; omega)
  · intro i hi; simp only [Finset.mem_range] at hi
    have hsub : n - (n - i) = i := by omega
    rw [hsub, mul_comm]

lemma ss_conv_assoc {R : Type*} [CommRing R] (A B C : ℕ → R) :
    ss_conv (ss_conv A B) C = ss_conv A (ss_conv B C) := by
  funext n; simp only [ss_conv]
  have h1 : ∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), A i * B (k - i)) * C (n - k) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if i ≤ k then A i * B (k - i) * C (n - k) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    refine ⟨i + j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hsub : n - i - (k - i) = n - k := by omega
    rw [hsub, mul_assoc]

lemma ss_conv_unit_left {R : Type*} [CommRing R] (A : ℕ → R) :
    ss_conv ss_unitSeq A = A := by
  funext n; simp only [ss_conv, ss_unitSeq]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; simp at h

lemma ss_conv_unit_right {R : Type*} [CommRing R] (A : ℕ → R) :
    ss_conv A ss_unitSeq = A := by
  rw [ss_conv_comm, ss_conv_unit_left]

lemma ss_conv_lin_geom {R : Type*} [CommRing R] (α : R) :
    ss_conv (ss_linSeq α) (ss_geomSeq α) = ss_unitSeq := by
  funext n; simp only [ss_conv, ss_linSeq, ss_geomSeq, ss_unitSeq]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range m,
        (if k + 1 + 1 = 0 then (1 : R) else if k + 1 + 1 = 1 then -α else 0) *
          α ^ (m + 1 - (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [h0]; simp [pow_succ]; ring

lemma ss_conv_const_mul_left {R : Type*} [CommRing R] (c : R) (A B : ℕ → R) :
    ss_conv (fun n => c * A n) B = fun n => c * ss_conv A B n := by
  funext n; simp only [ss_conv, Finset.mul_sum, mul_assoc]

lemma ss_conv_const_mul_right {R : Type*} [CommRing R] (c : R) (A B : ℕ → R) :
    ss_conv A (fun n => c * B n) = fun n => c * ss_conv A B n := by
  rw [ss_conv_comm, ss_conv_const_mul_left, ss_conv_comm]

lemma ss_conv_add_right {R : Type*} [CommRing R] (A B C : ℕ → R) :
    ss_conv A (fun n => B n + C n) = fun n => ss_conv A B n + ss_conv A C n := by
  funext n; simp only [ss_conv, mul_add, Finset.sum_add_distrib]

lemma ss_conv_shift_right {R : Type*} [CommRing R] (A B : ℕ → R) :
    ss_conv A (ss_shiftSeq B) = ss_shiftSeq (ss_conv A B) := by
  funext n
  cases n with
  | zero => simp [ss_conv, ss_shiftSeq]
  | succ m =>
    simp only [ss_conv, ss_shiftSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hne : m + 1 - i ≠ 0 := by omega
    have hsub : m + 1 - i - 1 = m - i := by omega
    simp [hne, hsub]

def ss_IsExpRec {R : Type*} [CommRing R] (w A : ℕ → R) : Prop :=
  A 0 = 1 ∧ ∀ n : ℕ, ((n + 1 : ℕ) : R) * A (n + 1) =
    ∑ k ∈ Finset.Icc 1 (n + 1), w k * A (n + 1 - k)

lemma ss_isExpRec_unique {R : Type*} [CommRing R] [Algebra ℝ R] {w A B : ℕ → R}
    (hA : ss_IsExpRec w A) (hB : ss_IsExpRec w B) : A = B := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hA.1, hB.1]
    | succ m =>
      have heq : ((m + 1 : ℕ) : R) * A (m + 1) = ((m + 1 : ℕ) : R) * B (m + 1) := by
        rw [hA.2 m, hB.2 m]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [ih (m + 1 - k) (by omega)]
      have hne : (m + 1 : ℝ) ≠ 0 := by positivity
      have hstep := congr_arg (fun z : R => ((m + 1 : ℝ)⁻¹) • z) heq
      have hcast : ∀ x : R, ((m + 1 : ℝ)⁻¹) • (((m + 1 : ℕ) : R) * x) = x := fun x => by
        rw [show ((m + 1 : ℕ) : R) = ((m + 1 : ℝ) • (1 : R)) by
          rw [Algebra.smul_def, mul_one, ← Nat.cast_add_one, map_natCast]]
        rw [smul_mul_assoc, one_mul, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hne, one_smul]
      rwa [hcast, hcast] at hstep

lemma ss_isExpRec_geom {R : Type*} [CommRing R] (α : R) :
    ss_IsExpRec (fun k => α ^ k) (ss_geomSeq α) := by
  refine ⟨by simp [ss_geomSeq], fun n => ?_⟩
  simp only [ss_geomSeq]
  have h : ∀ k ∈ Finset.Icc 1 (n + 1), α ^ k * α ^ (n + 1 - k) = α ^ (n + 1) := fun k hk => by
    simp only [Finset.mem_Icc] at hk
    rw [← pow_add, Nat.add_sub_of_le hk.2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

lemma ss_isExpRec_lin {R : Type*} [CommRing R] (β : R) :
    ss_IsExpRec (fun k => -(β ^ k)) (ss_linSeq β) := by
  refine ⟨by simp [ss_linSeq], fun n => ?_⟩
  cases n with
  | zero => simp [ss_linSeq]
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 2) =
        insert (m + 2) (insert (m + 1) (Finset.Icc 1 m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ Finset.Icc 1 m, -(β ^ k) * ss_linSeq β (m + 2 - k) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simp only [Finset.mem_Icc] at hk
        have h2 : m + 2 - k ≠ 0 ∧ m + 2 - k ≠ 1 := by omega
        simp [ss_linSeq, h2.1, h2.2]
    rw [hrest, add_zero]
    have hsub1 : m + 2 - (m + 2) = 0 := by omega
    have hsub2 : m + 2 - (m + 1) = 1 := by omega
    have hne0 : m + 2 ≠ 0 := by omega
    have hne1 : m + 2 ≠ 1 := by omega
    rw [hsub1, hsub2]
    simp only [ss_linSeq, hne0, hne1, one_ne_zero, ↓reduceIte, pow_succ]
    ring

lemma ss_isExpRec_conv {R : Type*} [CommRing R] {w₁ w₂ A B : ℕ → R}
    (hA : ss_IsExpRec w₁ A) (hB : ss_IsExpRec w₂ B) :
    ss_IsExpRec (fun k => w₁ k + w₂ k) (ss_conv A B) := by
  refine ⟨by simp [ss_conv, hA.1, hB.1], fun n => ?_⟩
  have h1 : ((n + 1 : ℕ) : R) * ss_conv A B (n + 1) =
      (∑ i ∈ Finset.range (n + 2), ((i : ℕ) : R) * A i * B (n + 1 - i)) +
      (∑ i ∈ Finset.range (n + 2), A i * (((n + 1 - i : ℕ) : R) * B (n + 1 - i))) := by
    rw [ss_conv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hadd : ((i : ℕ) : R) + ((n + 1 - i : ℕ) : R) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    rw [← hadd]; ring
  have hleft : ∑ i ∈ Finset.range (n + 2), ((i : ℕ) : R) * A i * B (n + 1 - i) =
      ∑ k ∈ Finset.Icc 1 (n + 1), w₁ k * ss_conv A B (n + 1 - k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hsub : ∀ i ∈ Finset.range (n + 1),
        ((i + 1 : ℕ) : R) * A (i + 1) * B (n + 1 - (i + 1)) =
        ∑ k ∈ Finset.Icc 1 (n + 1), if k ≤ i + 1 then w₁ k * A (i + 1 - k) * B (n - i) else 0 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [hA.2 i, Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 (n + 1)).filter (fun k => k ≤ i + 1) = Finset.Icc 1 (i + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [ss_conv, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i + 1 - k) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨j + k - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      have heq : n + 1 - k - (i + 1 - k) = n - i := by omega
      rw [heq, mul_assoc]
  have hright : ∑ i ∈ Finset.range (n + 2), A i * (((n + 1 - i : ℕ) : R) * B (n + 1 - i)) =
      ∑ k ∈ Finset.Icc 1 (n + 1), w₂ k * ss_conv A B (n + 1 - k) := by
    have hflip : ∑ i ∈ Finset.range (n + 2), A i * (((n + 1 - i : ℕ) : R) * B (n + 1 - i)) =
        ∑ j ∈ Finset.range (n + 2), ((j : ℕ) : R) * B j * A (n + 1 - j) := by
      refine Finset.sum_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; refine ⟨n + 1 - j, ?_, ?_⟩ <;> (simp only [Finset.mem_range] at hj ⊢; omega)
      · intro i hi; simp only [Finset.mem_range] at hi
        have hsub : n + 1 - (n + 1 - i) = i := by omega
        rw [hsub]; ring
    rw [hflip]
    -- Apply same argument as hleft with A and B swapped
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hsub : ∀ j ∈ Finset.range (n + 1),
        ((j + 1 : ℕ) : R) * B (j + 1) * A (n + 1 - (j + 1)) =
        ∑ k ∈ Finset.Icc 1 (n + 1), if k ≤ j + 1 then w₂ k * B (j + 1 - k) * A (n - j) else 0 := by
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [hB.2 j, Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 (n + 1)).filter (fun k => k ≤ j + 1) = Finset.Icc 1 (j + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [ss_conv_comm, ss_conv, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + 1 - k) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      refine ⟨i + k - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      have heq : n + 1 - k - (j + 1 - k) = n - j := by omega
      rw [heq, mul_assoc]
  rw [h1, hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma ss_Z_p_eq :
    ss_Z ss_p = ss_conv (ss_linSeq ss_X2) (ss_conv (ss_geomSeq ss_X0) (ss_geomSeq ss_X1)) := by
  refine ss_isExpRec_unique (w := ss_p) ⟨ss_Z_zero ss_p, ss_Z_rec ss_p⟩ ?_
  have h01 := ss_isExpRec_conv (ss_isExpRec_geom ss_X0) (ss_isExpRec_geom ss_X1)
  have h2 := ss_isExpRec_conv (ss_isExpRec_lin ss_X2) h01
  convert h2 using 1
  funext k; simp only [ss_p]; ring

lemma ss_X0_sub_X1_mul_Z_p (n : ℕ) :
    (ss_X0 - ss_X1) * ss_Z ss_p n =
      ss_X0 ^ n * (ss_X0 - ss_X2) - ss_X1 ^ n * (ss_X1 - ss_X2) := by
  rw [ss_Z_p_eq]
  have h01 : ∀ m : ℕ, (ss_X0 - ss_X1) * ss_conv (ss_geomSeq ss_X0) (ss_geomSeq ss_X1) m =
      ss_X0 ^ (m + 1) - ss_X1 ^ (m + 1) := by
    intro m
    simp only [ss_conv, ss_geomSeq]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ i ∈ Finset.range (m + 1), ss_X0 ^ i * ss_X1 ^ (m + 1 - i) =
          ss_X1 * ∑ i ∈ Finset.range (m + 1), ss_X0 ^ i * ss_X1 ^ (m - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        have hexp : m + 1 - i = (m - i) + 1 := by omega
        rw [hexp, pow_succ]; ring
      rw [hshift, mul_add]
      have h2 : (ss_X0 - ss_X1) * (ss_X1 * ∑ i ∈ Finset.range (m + 1), ss_X0 ^ i * ss_X1 ^ (m - i)) =
          ss_X1 * ((ss_X0 - ss_X1) * ∑ i ∈ Finset.range (m + 1), ss_X0 ^ i * ss_X1 ^ (m - i)) := by ring
      rw [h2, ih, Nat.sub_self, pow_zero, mul_one, pow_succ, pow_succ]
      ring
  cases n with
  | zero => simp [ss_conv, ss_linSeq, ss_geomSeq]
  | succ m =>
    have hexp : ss_conv (ss_linSeq ss_X2) (ss_conv (ss_geomSeq ss_X0) (ss_geomSeq ss_X1)) (m + 1) =
        ss_conv (ss_geomSeq ss_X0) (ss_geomSeq ss_X1) (m + 1) -
        ss_X2 * ss_conv (ss_geomSeq ss_X0) (ss_geomSeq ss_X1) m := by
      simp only [ss_conv]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range m, ss_linSeq ss_X2 (k + 1 + 1) *
          (∑ i ∈ Finset.range (m + 1 - (k + 1 + 1) + 1), ss_geomSeq ss_X0 i *
            ss_geomSeq ss_X1 (m + 1 - (k + 1 + 1) - i)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [ss_linSeq]
      rw [hrest]
      simp only [ss_linSeq, ↓reduceIte, one_mul, Nat.sub_zero, one_ne_zero, Nat.add_sub_cancel, zero_add]
      ring
    rw [hexp, mul_sub, h01 (m + 1), mul_left_comm, h01 m]
    rw [pow_succ, pow_succ]
    ring

lemma ss_div1_sub (F G : ss_T3) : ss_div1 (F - G) = ss_div1 F - ss_div1 G := by
  ext ⟨a, b, d⟩; simp [ss_div1, Finset.sum_sub_distrib]

lemma ss_div2_sub (F G : ss_T3) : ss_div2 (F - G) = ss_div2 F - ss_div2 G := by
  ext ⟨a, b, d⟩; simp [ss_div2, Finset.sum_sub_distrib]

lemma ss_div1_toT3_X1_pow_eq_zero (m : ℕ) (a b : ℕ) (d : ℕ) :
    ss_div1 (ss_toT3 (ss_X1 ^ m)) ((a : ℤ), (b : ℤ), d) = 0 := by
  simp only [ss_div1]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hpow : ss_X1 ^ m = MvPolynomial.monomial (Finsupp.single 1 m) 1 := by
    simp [ss_X1, MvPolynomial.X_pow_eq_monomial]
  rw [hpow, ss_toT3_monomial]
  rw [ite_eq_right_iff]
  intro h; have h0 := h.1; simp at h0; omega

lemma ss_div2_toT3_X0_pow_eq_zero (m : ℕ) (a b : ℕ) (d : ℕ) :
    ss_div2 (ss_toT3 (ss_X0 ^ m)) ((a : ℤ), (b : ℤ), d) = 0 := by
  simp only [ss_div2]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hpow : ss_X0 ^ m = MvPolynomial.monomial (Finsupp.single 0 m) 1 := by
    simp [ss_X0, MvPolynomial.X_pow_eq_monomial]
  rw [hpow, ss_toT3_monomial]
  rw [ite_eq_right_iff]
  intro h; have h1 := h.2.1; simp at h1; omega

lemma ss_div1_div2_comm (F : ss_T3) : ss_div1 (ss_div2 F) = ss_div2 (ss_div1 F) := by
  apply ss_act_P_injective
  have h1 : ss_act ss_P_poly (ss_div1 (ss_div2 F)) = F := by
    rw [ss_P_poly, mul_comm, ss_act_mul, ss_act_X0_sub_X2_div1, ss_act_X1_sub_X2_div2]
  have h2 : ss_act ss_P_poly (ss_div2 (ss_div1 F)) = F := by
    rw [ss_P_poly, ss_act_mul, ss_act_X1_sub_X2_div2, ss_act_X0_sub_X2_div1]
  rw [h1, h2]

lemma ss_expect_chi {n : ℕ} (a b d : ℕ) :
    snExpect (n := n) (ss_chi a b d) = 0 := by
  have hZ : ss_mulDelta (ss_toT3 (ss_Z ss_p n)) ((a : ℤ), (b : ℤ), d) =
      snExpect (n := n) (ss_chi a b d) := by
    simp only [ss_Z, snExpect, ss_chi, ss_toT3_smul, ss_toT3_sum, ss_mulDelta_smul,
      ss_mulDelta_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_eq_inv_mul]
    rfl
  rw [← hZ, ss_mulDelta, ss_act_toT3, ss_X0_sub_X1_mul_Z_p n, ss_toT3_sub, ss_div1_sub,
    ss_div2_sub, Pi.sub_apply]
  have ht1 : ss_div2 (ss_div1 (ss_toT3 (ss_X0 ^ n * (ss_X0 - ss_X2)))) ((a : ℤ), (b : ℤ), d) = 0 := by
    rw [mul_comm, ← ss_act_toT3, ss_div1_act_X0_sub_X2]
    exact ss_div2_toT3_X0_pow_eq_zero n a b d
  have ht2 : ss_div2 (ss_div1 (ss_toT3 (ss_X1 ^ n * (ss_X1 - ss_X2)))) ((a : ℤ), (b : ℤ), d) = 0 := by
    rw [← ss_div1_div2_comm, mul_comm, ← ss_act_toT3, ss_div2_act_X1_sub_X2]
    exact ss_div1_toT3_X1_pow_eq_zero n a b d
  rw [ht1, ht2, sub_self]

lemma ss_geom_diff_pow (u v : ss_P3) (k : ℕ) (hk : 1 ≤ k) :
    u ^ k - v ^ k = (u - v) * ∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range (m + 1), u ^ (j + 1) * v ^ (m + 1 + 1 - 1 - (j + 1)) =
        u * ∑ j ∈ Finset.range (m + 1), u ^ j * v ^ (m + 1 - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : m + 1 + 1 - 1 - (j + 1) = m + 1 - 1 - j := by omega
      rw [hexp, pow_succ]; ring
    rw [hshift, mul_add]
    have h2 : (u - v) * (u * ∑ j ∈ Finset.range (m + 1), u ^ j * v ^ (m + 1 - 1 - j)) =
        u * ((u - v) * ∑ j ∈ Finset.range (m + 1), u ^ j * v ^ (m + 1 - 1 - j)) := by ring
    rw [h2, ← ih]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, pow_succ]
    ring

lemma ss_toT3_X_pows (p q r a b d : ℕ) :
    ss_toT3 (ss_X0 ^ p * (ss_X1 ^ q * ss_X2 ^ r)) ((a : ℤ), (b : ℤ), d) =
      if a = p ∧ b = q ∧ d = r then 1 else 0 := by
  let e : Fin 3 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q + Finsupp.single 2 r
  have hmon : ss_X0 ^ p * (ss_X1 ^ q * ss_X2 ^ r) = MvPolynomial.monomial e 1 := by
    simp only [e, ss_X0, ss_X1, ss_X2, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
  rw [hmon, ss_toT3_monomial]
  have h0 : e 0 = p := by simp [e]
  have h1 : e 1 = q := by simp [e]
  have h2 : e 2 = r := by simp [e]
  rw [h0, h1, h2]
  simp only [Nat.cast_inj]

lemma ss_expect_fullCycleCount_chi {n k a b d : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hsum : a + b + d + 1 = n) :
    snExpect (n := n) (fun σ => (ss_fullCycleCount k σ : ℝ) * ss_chi a b d σ) =
      ((if k = n - a then (1 : ℝ) else 0) - (if k = n - b then (1 : ℝ) else 0)) / (k : ℝ) := by
  have hE := ss_expect_fullCycleCount_mul_cycleProd (R := ss_P3) hk1 hk2 ss_p
  have hmulD : snExpect (n := n) (fun σ => (ss_fullCycleCount k σ : ℝ) * ss_chi a b d σ) =
      ((k : ℝ)⁻¹) * ss_mulDelta (ss_toT3 (ss_p k * ss_Z ss_p (n - k))) ((a : ℤ), (b : ℤ), d) := by
    have h1 := congr_arg (fun P : ss_P3 => ss_mulDelta (ss_toT3 P) ((a : ℤ), (b : ℤ), d)) hE
    simp only [ss_toT3_smul, ss_toT3_sum, ss_mulDelta_smul, ss_mulDelta_sum, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply] at h1
    rw [snExpect, div_eq_inv_mul, ← h1]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsc : (ss_fullCycleCount k σ : ss_P3) * ss_G σ =
        (ss_fullCycleCount k σ : ℝ) • ss_G σ := by
      rw [Algebra.smul_def, map_natCast]
    change (ss_fullCycleCount k σ : ℝ) * ss_chi a b d σ =
      ss_mulDelta (ss_toT3 ((ss_fullCycleCount k σ : ss_P3) * ss_G σ)) ((a : ℤ), (b : ℤ), d)
    rw [hsc, ss_toT3_smul, ss_mulDelta_smul, Pi.smul_apply, smul_eq_mul, ss_chi]
  rw [hmulD, div_eq_inv_mul]
  refine congrArg ((k : ℝ)⁻¹ * ·) ?_
  rw [ss_mulDelta, ss_act_toT3]
  have halg : (ss_X0 - ss_X1) * (ss_p k * ss_Z ss_p (n - k)) =
      ((ss_X0 - ss_X2) * ss_X0 ^ n +
        ss_P_poly * (ss_X0 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X1 ^ j * ss_X2 ^ (k - 1 - j))) -
      ((ss_X1 - ss_X2) * ss_X1 ^ n +
        ss_P_poly * (ss_X1 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X0 ^ j * ss_X2 ^ (k - 1 - j))) := by
    rw [mul_left_comm, ss_X0_sub_X1_mul_Z_p (n - k)]
    have h1 : ss_p k * (ss_X0 ^ (n - k) * (ss_X0 - ss_X2)) =
        (ss_X0 - ss_X2) * ss_X0 ^ n +
        ss_P_poly * (ss_X0 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X1 ^ j * ss_X2 ^ (k - 1 - j)) := by
      have hp : ss_p k = ss_X0 ^ k + (ss_X1 ^ k - ss_X2 ^ k) := by simp [ss_p]; ring
      rw [hp, ss_geom_diff_pow ss_X1 ss_X2 k hk1, add_mul]
      have hpow : ss_X0 ^ k * ss_X0 ^ (n - k) = ss_X0 ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hk2]
      simp only [ss_P_poly]
      linear_combination (ss_X0 - ss_X2) * hpow
    have h2 : ss_p k * (ss_X1 ^ (n - k) * (ss_X1 - ss_X2)) =
        (ss_X1 - ss_X2) * ss_X1 ^ n +
        ss_P_poly * (ss_X1 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X0 ^ j * ss_X2 ^ (k - 1 - j)) := by
      have hp : ss_p k = ss_X1 ^ k + (ss_X0 ^ k - ss_X2 ^ k) := by simp [ss_p]; ring
      rw [hp, ss_geom_diff_pow ss_X0 ss_X2 k hk1, add_mul]
      have hpow : ss_X1 ^ k * ss_X1 ^ (n - k) = ss_X1 ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hk2]
      simp only [ss_P_poly]
      linear_combination (ss_X1 - ss_X2) * hpow
    rw [mul_sub, h1, h2]
  rw [halg, ss_toT3_sub, ss_div1_sub, ss_div2_sub, ss_toT3_add, ss_toT3_add,
    ss_div1_add, ss_div2_add, ss_div1_add, ss_div2_add]
  simp only [Pi.sub_apply, Pi.add_apply]
  have hz1 : ss_div2 (ss_div1 (ss_toT3 ((ss_X0 - ss_X2) * ss_X0 ^ n))) ((a : ℤ), (b : ℤ), d) = 0 := by
    rw [← ss_act_toT3, ss_div1_act_X0_sub_X2]; exact ss_div2_toT3_X0_pow_eq_zero n a b d
  have hz2 : ss_div2 (ss_div1 (ss_toT3 ((ss_X1 - ss_X2) * ss_X1 ^ n))) ((a : ℤ), (b : ℤ), d) = 0 := by
    rw [← ss_div1_div2_comm, ← ss_act_toT3, ss_div2_act_X1_sub_X2]; exact ss_div1_toT3_X1_pow_eq_zero n a b d
  have hc1 : ss_div2 (ss_div1 (ss_toT3 (ss_P_poly *
      (ss_X0 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X1 ^ j * ss_X2 ^ (k - 1 - j))))) ((a : ℤ), (b : ℤ), d) =
      if k = n - a then 1 else 0 := by
    have hinv : ss_div2 (ss_div1 (ss_act ss_P_poly
        (ss_toT3 (ss_X0 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X1 ^ j * ss_X2 ^ (k - 1 - j))))) =
        ss_toT3 (ss_X0 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X1 ^ j * ss_X2 ^ (k - 1 - j)) := by
      apply ss_act_P_injective; rw [ss_P_poly, ss_act_mul, ss_act_X1_sub_X2_div2, ss_act_X0_sub_X2_div1]
    rw [← ss_act_toT3, hinv, Finset.mul_sum, ss_toT3_sum, Finset.sum_apply]
    have hterm : ∀ j ∈ Finset.range k,
        ss_toT3 (ss_X0 ^ (n - k) * (ss_X1 ^ j * ss_X2 ^ (k - 1 - j))) ((a : ℤ), (b : ℤ), d) =
          if a = n - k ∧ b = j ∧ d = k - 1 - j then 1 else 0 :=
      fun j _ => ss_toT3_X_pows (n - k) j (k - 1 - j) a b d
    rw [Finset.sum_congr rfl hterm]
    by_cases hka : k = n - a
    · simp only [hka, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp; omega
      · intro j _ hjb; simp [hjb.symm]
      · intro hb; simp only [Finset.mem_range] at hb; exfalso; omega
    · simp only [hka, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : a ≠ n - k := by omega
      simp [hne]
  have hc2 : ss_div2 (ss_div1 (ss_toT3 (ss_P_poly *
      (ss_X1 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X0 ^ j * ss_X2 ^ (k - 1 - j))))) ((a : ℤ), (b : ℤ), d) =
      if k = n - b then 1 else 0 := by
    have hinv : ss_div2 (ss_div1 (ss_act ss_P_poly
        (ss_toT3 (ss_X1 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X0 ^ j * ss_X2 ^ (k - 1 - j))))) =
        ss_toT3 (ss_X1 ^ (n - k) * ∑ j ∈ Finset.range k, ss_X0 ^ j * ss_X2 ^ (k - 1 - j)) := by
      apply ss_act_P_injective; rw [ss_P_poly, ss_act_mul, ss_act_X1_sub_X2_div2, ss_act_X0_sub_X2_div1]
    rw [← ss_act_toT3, hinv, Finset.mul_sum, ss_toT3_sum, Finset.sum_apply]
    have hterm : ∀ j ∈ Finset.range k,
        ss_toT3 (ss_X1 ^ (n - k) * (ss_X0 ^ j * ss_X2 ^ (k - 1 - j))) ((a : ℤ), (b : ℤ), d) =
          if a = j ∧ b = n - k ∧ d = k - 1 - j then 1 else 0 := fun j _ => by
      rw [mul_left_comm]
      exact ss_toT3_X_pows j (n - k) (k - 1 - j) a b d
    rw [Finset.sum_congr rfl hterm]
    by_cases hkb : k = n - b
    · simp only [hkb, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp; omega
      · intro j _ hja; simp [hja.symm]
      · intro ha; simp only [Finset.mem_range] at ha; exfalso; omega
    · simp only [hkb, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : b ≠ n - k := by omega
      simp [hne]
  rw [hz1, hz2, hc1, hc2]; ring

/-! ### Section 5b: 6-variable super-Cauchy identity and orthonormality of `ss_chi` -/

abbrev ss_P6 := MvPolynomial (Fin 6) ℝ
abbrev ss_T6 := (ℤ × ℤ × ℕ) → (ℤ × ℤ × ℕ) → ℝ

def ss_x1 : ss_P6 := MvPolynomial.X 0
def ss_x2 : ss_P6 := MvPolynomial.X 1
def ss_y  : ss_P6 := MvPolynomial.X 2
def ss_u1 : ss_P6 := MvPolynomial.X 3
def ss_u2 : ss_P6 := MvPolynomial.X 4
def ss_v  : ss_P6 := MvPolynomial.X 5

def ss_idxL (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
def ss_idxR (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

lemma ss_idxL_inj : Function.Injective ss_idxL := fun i j h =>
  Fin.ext (by simpa [ss_idxL] using congr_arg Fin.val h)

lemma ss_idxR_inj : Function.Injective ss_idxR := fun i j h =>
  Fin.ext (by have := congr_arg Fin.val h; simp [ss_idxR] at this; omega)

def ss_embedL : ss_P3 →ₐ[ℝ] ss_P6 := MvPolynomial.rename ss_idxL
def ss_embedR : ss_P3 →ₐ[ℝ] ss_P6 := MvPolynomial.rename ss_idxR

lemma ss_mapDomain_idxL (m : Fin 3 →₀ ℕ) :
    (Finsupp.mapDomain ss_idxL m 0 = m 0) ∧
    (Finsupp.mapDomain ss_idxL m 1 = m 1) ∧
    (Finsupp.mapDomain ss_idxL m 2 = m 2) ∧
    (Finsupp.mapDomain ss_idxL m 3 = 0) ∧
    (Finsupp.mapDomain ss_idxL m 4 = 0) ∧
    (Finsupp.mapDomain ss_idxL m 5 = 0) := by
  have happ : ∀ i : Fin 3, Finsupp.mapDomain ss_idxL m (ss_idxL i) = m i :=
    fun i => Finsupp.mapDomain_apply_of_injective ss_idxL_inj m i
  refine ⟨happ 0, happ 1, happ 2, ?_, ?_, ?_⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [ss_idxL] at this; omega)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [ss_idxL] at this; omega)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [ss_idxL] at this; omega)

lemma ss_mapDomain_idxR (m : Fin 3 →₀ ℕ) :
    (Finsupp.mapDomain ss_idxR m 0 = 0) ∧
    (Finsupp.mapDomain ss_idxR m 1 = 0) ∧
    (Finsupp.mapDomain ss_idxR m 2 = 0) ∧
    (Finsupp.mapDomain ss_idxR m 3 = m 0) ∧
    (Finsupp.mapDomain ss_idxR m 4 = m 1) ∧
    (Finsupp.mapDomain ss_idxR m 5 = m 2) := by
  have happ : ∀ i : Fin 3, Finsupp.mapDomain ss_idxR m (ss_idxR i) = m i :=
    fun i => Finsupp.mapDomain_apply_of_injective ss_idxR_inj m i
  refine ⟨?_, ?_, ?_, happ 0, happ 1, happ 2⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [ss_idxR] at this)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [ss_idxR] at this)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp [ss_idxR] at this)

def ss_toT6 (P : ss_P6) : ss_T6 := fun ⟨a, b, d⟩ ⟨a', b', d'⟩ =>
  if 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a' ∧ 0 ≤ b' then
    P.coeff (Finsupp.single 0 a.toNat + Finsupp.single 1 b.toNat + Finsupp.single 2 d +
      Finsupp.single 3 a'.toNat + Finsupp.single 4 b'.toNat + Finsupp.single 5 d')
  else 0

lemma ss_toT6_zero : ss_toT6 0 = 0 := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩; simp [ss_toT6]

lemma ss_toT6_add (P Q : ss_P6) : ss_toT6 (P + Q) = ss_toT6 P + ss_toT6 Q := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [ss_toT6, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> ring

lemma ss_toT6_sub (P Q : ss_P6) : ss_toT6 (P - Q) = ss_toT6 P - ss_toT6 Q := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [ss_toT6, Pi.sub_apply, MvPolynomial.coeff_sub]
  split_ifs <;> ring

lemma ss_toT6_smul (c : ℝ) (P : ss_P6) : ss_toT6 (c • P) = c • ss_toT6 P := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [ss_toT6, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_smul]
  split_ifs <;> ring

lemma ss_toT6_sum {ι : Type*} (s : Finset ι) (f : ι → ss_P6) :
    ss_toT6 (∑ i ∈ s, f i) = ∑ i ∈ s, ss_toT6 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ss_toT6_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ss_toT6_add, ih]

lemma ss_finsupp_fin6_eq (m : Fin 6 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
      Finsupp.single 3 (m 3) + Finsupp.single 4 (m 4) + Finsupp.single 5 (m 5) := by
  ext i; fin_cases i <;> simp

lemma ss_toT6_monomial (m : Fin 6 →₀ ℕ) (r : ℝ) (a b : ℤ) (d : ℕ) (a' b' : ℤ) (d' : ℕ) :
    ss_toT6 (MvPolynomial.monomial m r) (a, b, d) (a', b', d') =
      if a = (m 0 : ℤ) ∧ b = (m 1 : ℤ) ∧ d = m 2 ∧
         a' = (m 3 : ℤ) ∧ b' = (m 4 : ℤ) ∧ d' = m 5 then r else 0 := by
  simp only [ss_toT6, MvPolynomial.coeff_monomial]
  by_cases h : a = (m 0 : ℤ) ∧ b = (m 1 : ℤ) ∧ d = m 2 ∧
      a' = (m 3 : ℤ) ∧ b' = (m 4 : ℤ) ∧ d' = m 5
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hm : m = Finsupp.single 0 ((m 0 : ℤ).toNat) + Finsupp.single 1 ((m 1 : ℤ).toNat) +
        Finsupp.single 2 (m 2) + Finsupp.single 3 ((m 3 : ℤ).toNat) +
        Finsupp.single 4 ((m 4 : ℤ).toNat) + Finsupp.single 5 (m 5) := by
      simpa using ss_finsupp_fin6_eq m
    simp only [Int.natCast_nonneg, and_self, ↓reduceIte, ← hm]
  · simp only [h, ↓reduceIte]
    split_ifs with hnn heq
    · exfalso; apply h
      have h0 := congr_arg (fun f : Fin 6 →₀ ℕ => f 0) heq
      have h1 := congr_arg (fun f : Fin 6 →₀ ℕ => f 1) heq
      have h2 := congr_arg (fun f : Fin 6 →₀ ℕ => f 2) heq
      have h3 := congr_arg (fun f : Fin 6 →₀ ℕ => f 3) heq
      have h4 := congr_arg (fun f : Fin 6 →₀ ℕ => f 4) heq
      have h5 := congr_arg (fun f : Fin 6 →₀ ℕ => f 5) heq
      simp at h0 h1 h2 h3 h4 h5
      omega
    · rfl
    · rfl

lemma ss_toT6_embedL_mul_embedR (P Q : ss_P3) (t1 t2 : ℤ × ℤ × ℕ) :
    ss_toT6 (ss_embedL P * ss_embedR Q) t1 t2 = ss_toT3 P t1 * ss_toT3 Q t2 := by
  induction P using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction Q using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      rcases t1 with ⟨a, b, d⟩
      rcases t2 with ⟨a', b', d'⟩
      simp only [ss_embedL, ss_embedR, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, ss_toT6_monomial, ss_toT3_monomial]
      have hL := ss_mapDomain_idxL m₁
      have hR := ss_mapDomain_idxR m₂
      simp only [Finsupp.add_apply, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2,
        hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2, add_zero, zero_add]
      by_cases hc1 : a = (m₁ 0 : ℤ) ∧ b = (m₁ 1 : ℤ) ∧ d = m₁ 2 <;>
        by_cases hc2 : a' = (m₂ 0 : ℤ) ∧ b' = (m₂ 1 : ℤ) ∧ d' = m₂ 2 <;>
        simp [hc1, hc2]
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [map_add, mul_add, ss_toT6_add, Pi.add_apply, Pi.add_apply, ih₁, ih₂, ss_toT3_add,
        Pi.add_apply, mul_add]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, add_mul, ss_toT6_add, Pi.add_apply, Pi.add_apply, ih₁, ih₂, ss_toT3_add,
      Pi.add_apply, add_mul]

def ss_act6 (Q : ss_P6) (W : ss_T6) : ss_T6 := fun ⟨a, b, d⟩ ⟨a', b', d'⟩ =>
  ∑ m ∈ Q.support,
    if m 2 ≤ d ∧ m 5 ≤ d' then
      Q.coeff m * W (a - (m 0 : ℤ), b - (m 1 : ℤ), d - m 2)
        (a' - (m 3 : ℤ), b' - (m 4 : ℤ), d' - m 5)
    else 0

lemma ss_act6_eq_sum_of_subset (Q : ss_P6) (W : ss_T6) (s : Finset (Fin 6 →₀ ℕ))
    (hs : Q.support ⊆ s) (a b : ℤ) (d : ℕ) (a' b' : ℤ) (d' : ℕ) :
    ss_act6 Q W (a, b, d) (a', b', d') =
      ∑ m ∈ s, if m 2 ≤ d ∧ m 5 ≤ d' then
        Q.coeff m * W (a - (m 0 : ℤ), b - (m 1 : ℤ), d - m 2)
          (a' - (m 3 : ℤ), b' - (m 4 : ℤ), d' - m 5)
      else 0 := by
  simp only [ss_act6]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]; simp

lemma ss_act6_monomial (m : Fin 6 →₀ ℕ) (r : ℝ) (W : ss_T6) (a b : ℤ) (d : ℕ) (a' b' : ℤ) (d' : ℕ) :
    ss_act6 (MvPolynomial.monomial m r) W (a, b, d) (a', b', d') =
      if m 2 ≤ d ∧ m 5 ≤ d' then
        r * W (a - (m 0 : ℤ), b - (m 1 : ℤ), d - m 2)
          (a' - (m 3 : ℤ), b' - (m 4 : ℤ), d' - m 5)
      else 0 := by
  rw [ss_act6_eq_sum_of_subset _ W {m} MvPolynomial.support_monomial_subset]
  simp [MvPolynomial.coeff_monomial]

lemma ss_act6_one (W : ss_T6) : ss_act6 1 W = W := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  change ss_act6 (MvPolynomial.monomial 0 1) W (a, b, d) (a', b', d') = W (a, b, d) (a', b', d')
  rw [ss_act6_monomial]; simp

lemma ss_act6_add (Q R : ss_P6) (W : ss_T6) : ss_act6 (Q + R) W = ss_act6 Q W + ss_act6 R W := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [Pi.add_apply]
  rw [ss_act6_eq_sum_of_subset (Q + R) W _ MvPolynomial.support_add,
    ss_act6_eq_sum_of_subset Q W _ Finset.subset_union_left,
    ss_act6_eq_sum_of_subset R W _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; split_ifs <;> ring

lemma ss_act6_map_add (Q : ss_P6) (W₁ W₂ : ss_T6) :
    ss_act6 Q (W₁ + W₂) = ss_act6 Q W₁ + ss_act6 Q W₂ := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [ss_act6, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> ring

lemma ss_act6_map_smul (Q : ss_P6) (c : ℝ) (W : ss_T6) :
    ss_act6 Q (c • W) = c • ss_act6 Q W := by
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [ss_act6, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> ring

lemma ss_act6_mul (Q R : ss_P6) (W : ss_T6) :
    ss_act6 (Q * R) W = ss_act6 Q (ss_act6 R W) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction R using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      ext ⟨a, b, d⟩ ⟨a', b', d'⟩
      rw [MvPolynomial.monomial_mul_monomial, ss_act6_monomial, ss_act6_monomial]
      by_cases h1 : m₁ 2 ≤ d ∧ m₁ 5 ≤ d'
      · simp only [h1, and_self, ↓reduceIte, ss_act6_monomial]
        by_cases h2 : m₂ 2 ≤ d - m₁ 2 ∧ m₂ 5 ≤ d' - m₁ 5
        · have h12 : m₁ 2 + m₂ 2 ≤ d ∧ m₁ 5 + m₂ 5 ≤ d' := by omega
          simp only [Finsupp.add_apply, h12, h2, and_self, ↓reduceIte, Nat.cast_add]
          have ha : a - ((m₁ 0 : ℤ) + (m₂ 0 : ℤ)) = a - (m₁ 0 : ℤ) - (m₂ 0 : ℤ) := by omega
          have hb : b - ((m₁ 1 : ℤ) + (m₂ 1 : ℤ)) = b - (m₁ 1 : ℤ) - (m₂ 1 : ℤ) := by omega
          have hd : d - (m₁ 2 + m₂ 2) = d - m₁ 2 - m₂ 2 := by omega
          have ha' : a' - ((m₁ 3 : ℤ) + (m₂ 3 : ℤ)) = a' - (m₁ 3 : ℤ) - (m₂ 3 : ℤ) := by omega
          have hb' : b' - ((m₁ 4 : ℤ) + (m₂ 4 : ℤ)) = b' - (m₁ 4 : ℤ) - (m₂ 4 : ℤ) := by omega
          have hd' : d' - (m₁ 5 + m₂ 5) = d' - m₁ 5 - m₂ 5 := by omega
          rw [ha, hb, hd, ha', hb', hd']; ring
        · have h12 : ¬ (m₁ 2 + m₂ 2 ≤ d ∧ m₁ 5 + m₂ 5 ≤ d') := by omega
          simp only [Finsupp.add_apply, h12, h2, ↓reduceIte, mul_zero]
      · have h12 : ¬ (m₁ 2 + m₂ 2 ≤ d ∧ m₁ 5 + m₂ 5 ≤ d') := by omega
        simp only [Finsupp.add_apply, h12, h1, ↓reduceIte]
    | add R₁ R₂ ih₁ ih₂ =>
      rw [mul_add, ss_act6_add, ih₁, ih₂, ss_act6_add, ss_act6_map_add]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [add_mul, ss_act6_add, ih₁, ih₂, ss_act6_add]

lemma ss_act6_toT6 (Q R : ss_P6) : ss_act6 Q (ss_toT6 R) = ss_toT6 (Q * R) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction R using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      ext ⟨a, b, d⟩ ⟨a', b', d'⟩
      rw [MvPolynomial.monomial_mul_monomial, ss_act6_monomial, ss_toT6_monomial, ss_toT6_monomial]
      simp only [Finsupp.add_apply, Nat.cast_add]
      split_ifs with h1 h2 h3 h4
      · ring
      · exfalso; omega
      · exfalso; omega
      · ring
      · exfalso; omega
      · ring
    | add R₁ R₂ ih₁ ih₂ =>
      rw [mul_add, ss_toT6_add, ss_act6_map_add, ih₁, ih₂, ss_toT6_add]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [add_mul, ss_act6_add, ih₁, ih₂, ss_toT6_add]

def ss_actL (Q : ss_P3) (W : ss_T6) : ss_T6 := fun t1 t2 => ss_act Q (fun s => W s t2) t1
def ss_actR (Q : ss_P3) (W : ss_T6) : ss_T6 := fun t1 t2 => ss_act Q (fun s => W t1 s) t2
def ss_divL1 (W : ss_T6) : ss_T6 := fun t1 t2 => ss_div1 (fun s => W s t2) t1
def ss_divL2 (W : ss_T6) : ss_T6 := fun t1 t2 => ss_div2 (fun s => W s t2) t1
def ss_divR1 (W : ss_T6) : ss_T6 := fun t1 t2 => ss_div1 (fun s => W t1 s) t2
def ss_divR2 (W : ss_T6) : ss_T6 := fun t1 t2 => ss_div2 (fun s => W t1 s) t2
def ss_mulDeltaL (W : ss_T6) : ss_T6 := fun t1 t2 => ss_mulDelta (fun s => W s t2) t1
def ss_mulDeltaR (W : ss_T6) : ss_T6 := fun t1 t2 => ss_mulDelta (fun s => W t1 s) t2

lemma ss_act6_embedL (Q : ss_P3) (W : ss_T6) : ss_act6 (ss_embedL Q) W = ss_actL Q W := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m r =>
    ext ⟨a, b, d⟩ ⟨a', b', d'⟩
    simp only [ss_embedL, MvPolynomial.rename_monomial, ss_act6_monomial, ss_actL, ss_act_monomial]
    have hL := ss_mapDomain_idxL m
    simp only [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2,
      Nat.zero_le, and_true, Nat.cast_zero, sub_zero, Nat.sub_zero]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [map_add, ss_act6_add, ih₁, ih₂]
    ext t1 t2; simp only [ss_actL, ss_act_add, Pi.add_apply]

lemma ss_act6_embedR (Q : ss_P3) (W : ss_T6) : ss_act6 (ss_embedR Q) W = ss_actR Q W := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m r =>
    ext ⟨a, b, d⟩ ⟨a', b', d'⟩
    simp only [ss_embedR, MvPolynomial.rename_monomial, ss_act6_monomial, ss_actR, ss_act_monomial]
    have hR := ss_mapDomain_idxR m
    simp only [hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      Nat.zero_le, true_and, Nat.cast_zero, sub_zero, Nat.sub_zero]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [map_add, ss_act6_add, ih₁, ih₂]
    ext t1 t2; simp only [ss_actR, ss_act_add, Pi.add_apply]

lemma ss_actL_P_injective : Function.Injective (ss_actL ss_P_poly) := by
  intro W₁ W₂ h
  ext t1 t2
  have ht2 : ss_act ss_P_poly (fun s => W₁ s t2) = ss_act ss_P_poly (fun s => W₂ s t2) := by
    ext s; exact congr_fun (congr_fun h s) t2
  exact congr_fun (ss_act_P_injective ht2) t1

lemma ss_actR_P_injective : Function.Injective (ss_actR ss_P_poly) := by
  intro W₁ W₂ h
  ext t1 t2
  have ht1 : ss_act ss_P_poly (fun s => W₁ t1 s) = ss_act ss_P_poly (fun s => W₂ t1 s) := by
    ext s; exact congr_fun (congr_fun h t1) s
  exact congr_fun (ss_act_P_injective ht1) t2

lemma ss_act6_mulDeltaL (Q : ss_P6) (W : ss_T6) :
    ss_act6 Q (ss_mulDeltaL W) = ss_mulDeltaL (ss_act6 Q W) := by
  apply ss_actL_P_injective
  have h1 : ss_actL ss_P_poly (ss_act6 Q (ss_mulDeltaL W)) =
      ss_act6 Q (ss_actL ss_P_poly (ss_mulDeltaL W)) := by
    rw [← ss_act6_embedL, ← ss_act6_mul, mul_comm, ss_act6_mul, ss_act6_embedL]
  have h2 : ss_actL ss_P_poly (ss_mulDeltaL W) = ss_actL (ss_X0 - ss_X1) W := by
    ext t1 t2; exact congr_fun (ss_act_P_mulDelta (fun s => W s t2)) t1
  have h3 : ss_actL ss_P_poly (ss_mulDeltaL (ss_act6 Q W)) = ss_actL (ss_X0 - ss_X1) (ss_act6 Q W) := by
    ext t1 t2; exact congr_fun (ss_act_P_mulDelta (fun s => ss_act6 Q W s t2)) t1
  rw [h1, h2, h3, ← ss_act6_embedL, ← ss_act6_embedL, ← ss_act6_mul, ← ss_act6_mul, mul_comm]

lemma ss_act6_mulDeltaR (Q : ss_P6) (W : ss_T6) :
    ss_act6 Q (ss_mulDeltaR W) = ss_mulDeltaR (ss_act6 Q W) := by
  apply ss_actR_P_injective
  have h1 : ss_actR ss_P_poly (ss_act6 Q (ss_mulDeltaR W)) =
      ss_act6 Q (ss_actR ss_P_poly (ss_mulDeltaR W)) := by
    rw [← ss_act6_embedR, ← ss_act6_mul, mul_comm, ss_act6_mul, ss_act6_embedR]
  have h2 : ss_actR ss_P_poly (ss_mulDeltaR W) = ss_actR (ss_X0 - ss_X1) W := by
    ext t1 t2; exact congr_fun (ss_act_P_mulDelta (fun s => W t1 s)) t2
  have h3 : ss_actR ss_P_poly (ss_mulDeltaR (ss_act6 Q W)) = ss_actR (ss_X0 - ss_X1) (ss_act6 Q W) := by
    ext t1 t2; exact congr_fun (ss_act_P_mulDelta (fun s => ss_act6 Q W t1 s)) t2
  rw [h1, h2, h3, ← ss_act6_embedR, ← ss_act6_embedR, ← ss_act6_mul, ← ss_act6_mul, mul_comm]

def ss_conv6 (D : ℕ → ss_P6) (W : ℕ → ss_T6) (n : ℕ) : ss_T6 :=
  ∑ i ∈ Finset.range (n + 1), ss_act6 (D i) (W (n - i))

lemma ss_conv6_unique {D : ℕ → ss_P6} (hD0 : D 0 = 1) {W₁ W₂ : ℕ → ss_T6}
    (h : ss_conv6 D W₁ = ss_conv6 D W₂) : W₁ = W₂ := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congr_fun h n
    simp only [ss_conv6] at hn
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hn
    simp only [hD0, ss_act6_one, Nat.sub_zero] at hn
    have htail : ∑ k ∈ Finset.range n, ss_act6 (D (k + 1)) (W₁ (n - (k + 1))) =
        ∑ k ∈ Finset.range n, ss_act6 (D (k + 1)) (W₂ (n - (k + 1))) :=
      Finset.sum_congr rfl fun k hk => by
        simp only [Finset.mem_range] at hk
        rw [ih (n - (k + 1)) (by omega)]
    rw [htail] at hn
    exact add_left_cancel hn

lemma ss_conv6_toT6 (D P : ℕ → ss_P6) (n : ℕ) :
    ss_conv6 D (fun k => ss_toT6 (P k)) n = ss_toT6 (ss_conv D P n) := by
  simp only [ss_conv6, ss_conv, ss_toT6_sum, ss_act6_toT6]

lemma ss_act6_conv6 (Q : ss_P6) (D : ℕ → ss_P6) (W : ℕ → ss_T6) (n : ℕ) :
    ss_act6 Q (ss_conv6 D W n) = ss_conv6 D (fun k => ss_act6 Q (W k)) n := by
  simp only [ss_conv6]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ss_T6),
      ss_act6 Q (∑ i ∈ s, f i) = ∑ i ∈ s, ss_act6 Q (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => ext ⟨a, b, d⟩ ⟨a', b', d'⟩; simp [ss_act6]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ss_act6_map_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ss_act6_mul, ← ss_act6_mul, mul_comm]

def ss_w6 (k : ℕ) : ss_P6 :=
  (ss_x1 ^ k + ss_x2 ^ k - ss_y ^ k) * (ss_u1 ^ k + ss_u2 ^ k - ss_v ^ k)

def ss_Dseq : ℕ → ss_P6 :=
  ss_conv (ss_linSeq (ss_x1 * ss_u1))
    (ss_conv (ss_linSeq (ss_x1 * ss_u2))
      (ss_conv (ss_linSeq (ss_x2 * ss_u1))
        (ss_conv (ss_linSeq (ss_x2 * ss_u2)) (ss_linSeq (ss_y * ss_v)))))

def ss_Nseq : ℕ → ss_P6 :=
  ss_conv (ss_linSeq (ss_x1 * ss_v))
    (ss_conv (ss_linSeq (ss_x2 * ss_v))
      (ss_conv (ss_linSeq (ss_y * ss_u1)) (ss_linSeq (ss_y * ss_u2))))

lemma ss_Dseq_zero : ss_Dseq 0 = 1 := by
  simp [ss_Dseq, ss_conv, ss_linSeq]

lemma ss_conv_Dseq_Z_w6 : ss_conv ss_Dseq (ss_Z ss_w6) = ss_Nseq := by
  have hZ : ss_Z ss_w6 =
      ss_conv ss_Nseq
        (ss_conv (ss_geomSeq (ss_x1 * ss_u1))
          (ss_conv (ss_geomSeq (ss_x1 * ss_u2))
            (ss_conv (ss_geomSeq (ss_x2 * ss_u1))
              (ss_conv (ss_geomSeq (ss_x2 * ss_u2)) (ss_geomSeq (ss_y * ss_v)))))) := by
    refine ss_isExpRec_unique (w := ss_w6) ⟨ss_Z_zero ss_w6, ss_Z_rec ss_w6⟩ ?_
    have hN : ss_IsExpRec (fun k => -((ss_x1 * ss_v) ^ k) + (-((ss_x2 * ss_v) ^ k) +
        (-((ss_y * ss_u1) ^ k) + -((ss_y * ss_u2) ^ k)))) ss_Nseq :=
      ss_isExpRec_conv (ss_isExpRec_lin _)
        (ss_isExpRec_conv (ss_isExpRec_lin _)
          (ss_isExpRec_conv (ss_isExpRec_lin _) (ss_isExpRec_lin _)))
    have hG : ss_IsExpRec (fun k => (ss_x1 * ss_u1) ^ k + ((ss_x1 * ss_u2) ^ k +
        ((ss_x2 * ss_u1) ^ k + ((ss_x2 * ss_u2) ^ k + (ss_y * ss_v) ^ k)))) _ :=
      ss_isExpRec_conv (ss_isExpRec_geom _)
        (ss_isExpRec_conv (ss_isExpRec_geom _)
          (ss_isExpRec_conv (ss_isExpRec_geom _)
            (ss_isExpRec_conv (ss_isExpRec_geom _) (ss_isExpRec_geom _))))
    have hall := ss_isExpRec_conv hN hG
    convert hall using 1
    funext k; simp only [ss_w6, mul_pow]; ring
  rw [hZ, ss_Dseq]
  -- Cancel each linSeq against its matching geomSeq!
  have hcancel : ∀ (a : ss_P6) (A B : ℕ → ss_P6),
      ss_conv (ss_conv (ss_linSeq a) A) (ss_conv (ss_geomSeq a) B) = ss_conv A B := by
    intro a A B
    calc ss_conv (ss_conv (ss_linSeq a) A) (ss_conv (ss_geomSeq a) B)
        = ss_conv (ss_conv (ss_linSeq a) (ss_geomSeq a)) (ss_conv A B) := by
            rw [ss_conv_assoc, ss_conv_comm A, ss_conv_assoc, ← ss_conv_assoc (ss_linSeq a)]
            rw [ss_conv_comm B A]
      _ = ss_conv A B := by rw [ss_conv_lin_geom, ss_conv_unit_left]
  rw [ss_conv_comm ss_Nseq, ← ss_conv_assoc]
  rw [hcancel, hcancel, hcancel, hcancel, ss_conv_lin_geom, ss_conv_unit_left]

lemma ss_conv_lin2_eval {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    ss_conv (ss_linSeq x) (ss_linSeq y) k =
      match k with | 0 => 1 | 1 => -(x + y) | 2 => x * y | _ + 3 => 0 := by
  match k with
  | 0 => simp [ss_conv, ss_linSeq]
  | 1 => simp [ss_conv, ss_linSeq, Finset.sum_range_succ]
  | 2 => simp [ss_conv, ss_linSeq, Finset.sum_range_succ]
  | m + 3 =>
    simp only [ss_conv]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    by_cases hi2 : i ≤ 1
    · have hgt : m + 3 - i ≠ 0 ∧ m + 3 - i ≠ 1 := by omega
      simp [ss_linSeq, hgt.1, hgt.2]
    · have hgt : i ≠ 0 ∧ i ≠ 1 := by omega
      simp [ss_linSeq, hgt.1, hgt.2]

lemma ss_conv_lin4_eval {R : Type*} [CommRing R] (a b c d : R) (n : ℕ) :
    ss_conv (ss_linSeq a) (ss_conv (ss_linSeq b) (ss_conv (ss_linSeq c) (ss_linSeq d))) n =
      match n with
      | 0 => 1
      | 1 => -(a + b + c + d)
      | 2 => a * b + a * c + a * d + b * c + b * d + c * d
      | 3 => -(a * b * c + a * b * d + a * c * d + b * c * d)
      | 4 => a * b * c * d
      | _ + 5 => 0 := by
  rw [← ss_conv_assoc (ss_linSeq a) (ss_linSeq b)]
  match n with
  | 0 => rw [ss_conv]; simp [ss_conv_lin2_eval]
  | 1 => rw [ss_conv]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, ss_conv_lin2_eval]; ring
  | 2 => rw [ss_conv]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, ss_conv_lin2_eval]; ring
  | 3 => rw [ss_conv]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, ss_conv_lin2_eval]; ring
  | 4 => rw [ss_conv]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, ss_conv_lin2_eval]; ring
  | m + 5 =>
    rw [ss_conv]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    by_cases hi2 : i ≤ 2
    · obtain ⟨r, hr⟩ : ∃ r, m + 5 - i = r + 3 := ⟨m + 2 - i, by omega⟩
      rw [hr, ss_conv_lin2_eval c d (r + 3)]; simp
    · obtain ⟨r, hr⟩ : ∃ r, i = r + 3 := ⟨i - 3, by omega⟩
      rw [hr, ss_conv_lin2_eval a b (r + 3)]; simp

lemma ss_conv_lin2_shift_eval {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ss_shiftSeq (ss_conv (ss_linSeq a) (ss_linSeq b)) n =
      match n with
      | 0 => 0
      | 1 => 1
      | 2 => -(a + b)
      | 3 => a * b
      | _ + 4 => 0 := by
  match n with
  | 0 => simp [ss_shiftSeq]
  | 1 => simp [ss_shiftSeq, ss_conv_lin2_eval]
  | 2 => simp [ss_shiftSeq, ss_conv_lin2_eval]
  | 3 => simp [ss_shiftSeq, ss_conv_lin2_eval]
  | m + 4 =>
    simp only [ss_shiftSeq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have hsub : m + 4 - 1 = m + 3 := by omega
    rw [hsub]
    exact ss_conv_lin2_eval a b (m + 3)

lemma ss_super_cauchy_ring_eq {R : Type*} [CommRing R] (x1 x2 y u1 u2 v : R) (n : ℕ) :
    let Px := (x1 - y) * (x2 - y)
    let Pu := (u1 - v) * (u2 - v)
    let Dseq : ℕ → R :=
      ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x1 * u2))
          (ss_conv (ss_linSeq (x2 * u1))
            (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))))
    let Nseq : ℕ → R :=
      ss_conv (ss_linSeq (x1 * v))
        (ss_conv (ss_linSeq (x2 * v))
          (ss_conv (ss_linSeq (y * u1)) (ss_linSeq (y * u2))))
    let T12 : ℕ → R := fun m =>
      ss_conv (ss_geomSeq (x1 * u1))
        (ss_conv (ss_geomSeq (x2 * u2)) (ss_shiftSeq (ss_geomSeq (y * v)))) m -
      ss_conv (ss_geomSeq (x1 * u2))
        (ss_conv (ss_geomSeq (x2 * u1)) (ss_shiftSeq (ss_geomSeq (y * v)))) m
    let Rpoly : ℕ → R := fun m =>
      Px * Pu * T12 m +
      (x1 - y) * (u1 - v) * ss_geomSeq (x1 * u1) m -
      (x1 - y) * (u2 - v) * ss_geomSeq (x1 * u2) m -
      (x2 - y) * (u1 - v) * ss_geomSeq (x2 * u1) m +
      (x2 - y) * (u2 - v) * ss_geomSeq (x2 * u2) m
    ss_conv Dseq Rpoly n = (x1 - x2) * (u1 - u2) * Nseq n := by
  intro Px Pu Dseq Nseq T12 Rpoly
  have hcancel1 : ∀ (a : R) (A : ℕ → R),
      ss_conv (ss_conv (ss_linSeq a) A) (ss_geomSeq a) = A := fun a A => by
    rw [ss_conv_comm (ss_linSeq a) A, ss_conv_assoc, ss_conv_lin_geom, ss_conv_unit_right]
  have hc3 : ∀ (a b c : R) (A : ℕ → R),
      ss_conv (ss_conv A (ss_conv (ss_linSeq a) (ss_conv (ss_linSeq b) (ss_linSeq c))))
        (ss_conv (ss_geomSeq a) (ss_conv (ss_geomSeq b) (ss_shiftSeq (ss_geomSeq c)))) =
      ss_shiftSeq A := by
    intro a b c A
    rw [ss_conv_shift_right, ss_conv_shift_right, ss_conv_shift_right]
    congr 1
    rw [ss_conv_assoc]
    have h1 : ss_conv (ss_conv (ss_linSeq a) (ss_conv (ss_linSeq b) (ss_linSeq c)))
        (ss_conv (ss_geomSeq a) (ss_conv (ss_geomSeq b) (ss_geomSeq c))) = ss_unitSeq := by
      have hc : ∀ (z : R) (X Y : ℕ → R),
          ss_conv (ss_conv (ss_linSeq z) X) (ss_conv (ss_geomSeq z) Y) = ss_conv X Y := fun z X Y => by
        rw [ss_conv_assoc, ss_conv_comm X, ss_conv_assoc, ← ss_conv_assoc (ss_linSeq z),
          ss_conv_lin_geom, ss_conv_unit_left, ss_conv_comm]
      rw [hc, hc, ss_conv_lin_geom]
    rw [h1, ss_conv_unit_right]
  have hT1 : ss_conv Dseq (fun m => ss_conv (ss_geomSeq (x1 * u1))
      (ss_conv (ss_geomSeq (x2 * u2)) (ss_shiftSeq (ss_geomSeq (y * v)))) m) =
      ss_shiftSeq (ss_conv (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u1))) := by
    have hre : Dseq = ss_conv (ss_conv (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u1)))
        (ss_conv (ss_linSeq (x1 * u1)) (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) := by
      change ss_conv (ss_linSeq (x1 * u1))
          (ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u1))
            (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v))))) = _
      rw [← ss_conv_assoc (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u1)),
        ← ss_conv_assoc (ss_linSeq (x1 * u1)),
        ss_conv_comm (ss_linSeq (x1 * u1)) (ss_conv (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u1))),
        ss_conv_assoc]
    rw [hre]; exact hc3 _ _ _ _
  have hT2 : ss_conv Dseq (fun m => ss_conv (ss_geomSeq (x1 * u2))
      (ss_conv (ss_geomSeq (x2 * u1)) (ss_shiftSeq (ss_geomSeq (y * v)))) m) =
      ss_shiftSeq (ss_conv (ss_linSeq (x1 * u1)) (ss_linSeq (x2 * u2))) := by
    have hre : Dseq = ss_conv (ss_conv (ss_linSeq (x1 * u1)) (ss_linSeq (x2 * u2)))
        (ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u1)) (ss_linSeq (y * v)))) := by
      change ss_conv (ss_linSeq (x1 * u1))
          (ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u1))
            (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v))))) = _
      have hmid : ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u1))
            (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) =
          ss_conv (ss_linSeq (x2 * u2)) (ss_conv (ss_linSeq (x1 * u2))
            (ss_conv (ss_linSeq (x2 * u1)) (ss_linSeq (y * v)))) := by
        rw [← ss_conv_assoc (ss_linSeq (x2 * u1)), ss_conv_comm (ss_linSeq (x2 * u1)) (ss_linSeq (x2 * u2)),
          ss_conv_assoc, ← ss_conv_assoc (ss_linSeq (x1 * u2)),
          ss_conv_comm (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u2)), ss_conv_assoc]
      rw [hmid, ← ss_conv_assoc]
    rw [hre]; exact hc3 _ _ _ _
  have hT3 : ss_conv Dseq (ss_geomSeq (x1 * u1)) =
      ss_conv (ss_linSeq (x1 * u2))
        (ss_conv (ss_linSeq (x2 * u1))
          (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) := hcancel1 _ _
  have hT4 : ss_conv Dseq (ss_geomSeq (x1 * u2)) =
      ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x2 * u1))
          (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) := by
    have hre : Dseq = ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x2 * u1)) (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v))))) := by
      dsimp only [Dseq]
      rw [← ss_conv_assoc, ss_conv_comm (ss_linSeq (x1 * u1)) (ss_linSeq (x1 * u2)), ss_conv_assoc]
    rw [hre]; exact hcancel1 _ _
  have hT5 : ss_conv Dseq (ss_geomSeq (x2 * u1)) =
      ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x1 * u2))
          (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) := by
    have hre : Dseq = ss_conv (ss_linSeq (x2 * u1)) (ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v))))) := by
      dsimp only [Dseq]
      rw [← ss_conv_assoc (ss_linSeq (x1 * u2)), ss_conv_comm (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u1)),
        ss_conv_assoc, ← ss_conv_assoc (ss_linSeq (x1 * u1)),
        ss_conv_comm (ss_linSeq (x1 * u1)) (ss_linSeq (x2 * u1)), ss_conv_assoc]
    rw [hre]; exact hcancel1 _ _
  have hT6 : ss_conv Dseq (ss_geomSeq (x2 * u2)) =
      ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x1 * u2))
          (ss_conv (ss_linSeq (x2 * u1)) (ss_linSeq (y * v)))) := by
    have hre : Dseq = ss_conv (ss_linSeq (x2 * u2)) (ss_conv (ss_linSeq (x1 * u1))
        (ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u1)) (ss_linSeq (y * v))))) := by
      dsimp only [Dseq]
      rw [← ss_conv_assoc (ss_linSeq (x2 * u1)), ss_conv_comm (ss_linSeq (x2 * u1)) (ss_linSeq (x2 * u2)),
        ss_conv_assoc, ← ss_conv_assoc (ss_linSeq (x1 * u2)),
        ss_conv_comm (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u2)), ss_conv_assoc,
        ← ss_conv_assoc (ss_linSeq (x1 * u1)),
        ss_conv_comm (ss_linSeq (x1 * u1)) (ss_linSeq (x2 * u2)), ss_conv_assoc]
    rw [hre]; exact hcancel1 _ _
  have hsub : ∀ A B : ℕ → R, ss_conv Dseq (fun m => A m - B m) n =
      ss_conv Dseq A n - ss_conv Dseq B n := fun A B => by
    simp only [ss_conv, mul_sub, Finset.sum_sub_distrib]
  have hexpand : ss_conv Dseq Rpoly n =
      Px * Pu * (ss_shiftSeq (ss_conv (ss_linSeq (x1 * u2)) (ss_linSeq (x2 * u1))) n -
        ss_shiftSeq (ss_conv (ss_linSeq (x1 * u1)) (ss_linSeq (x2 * u2))) n) +
      (x1 - y) * (u1 - v) *
        ss_conv (ss_linSeq (x1 * u2)) (ss_conv (ss_linSeq (x2 * u1))
          (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) n -
      (x1 - y) * (u2 - v) *
        ss_conv (ss_linSeq (x1 * u1)) (ss_conv (ss_linSeq (x2 * u1))
          (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) n -
      (x2 - y) * (u1 - v) *
        ss_conv (ss_linSeq (x1 * u1)) (ss_conv (ss_linSeq (x1 * u2))
          (ss_conv (ss_linSeq (x2 * u2)) (ss_linSeq (y * v)))) n +
      (x2 - y) * (u2 - v) *
        ss_conv (ss_linSeq (x1 * u1)) (ss_conv (ss_linSeq (x1 * u2))
          (ss_conv (ss_linSeq (x2 * u1)) (ss_linSeq (y * v)))) n := by
    simp only [Rpoly, T12, ss_conv_add_right, hsub, ss_conv_const_mul_right]
    rw [congr_fun hT1 n, congr_fun hT2 n, congr_fun hT3 n, congr_fun hT4 n, congr_fun hT5 n,
      congr_fun hT6 n]
  rw [hexpand]
  dsimp only [Nseq]
  match n with
  | 0 => simp only [ss_conv_lin2_shift_eval, ss_conv_lin4_eval, Px, Pu]; ring
  | 1 => simp only [ss_conv_lin2_shift_eval, ss_conv_lin4_eval, Px, Pu]; ring
  | 2 => simp only [ss_conv_lin2_shift_eval, ss_conv_lin4_eval, Px, Pu]; ring
  | 3 => simp only [ss_conv_lin2_shift_eval, ss_conv_lin4_eval, Px, Pu]; ring
  | 4 => simp only [ss_conv_lin2_shift_eval, ss_conv_lin4_eval, Px, Pu]; ring
  | m + 5 =>
    have hm4 : m + 5 = (m + 1) + 4 := by omega
    simp only [ss_conv_lin4_eval, hm4, ss_conv_lin2_shift_eval]; ring

def ss_T12_poly (n : ℕ) : ss_P6 :=
  ss_conv (ss_geomSeq (ss_x1 * ss_u1))
    (ss_conv (ss_geomSeq (ss_x2 * ss_u2)) (ss_shiftSeq (ss_geomSeq (ss_y * ss_v)))) n -
  ss_conv (ss_geomSeq (ss_x1 * ss_u2))
    (ss_conv (ss_geomSeq (ss_x2 * ss_u1)) (ss_shiftSeq (ss_geomSeq (ss_y * ss_v)))) n

def ss_Rseq (n : ℕ) : ss_T6 :=
  ss_toT6 (ss_T12_poly n) +
  ss_divL2 (ss_divR2 (ss_toT6 ((ss_x1 * ss_u1) ^ n))) -
  ss_divL2 (ss_divR1 (ss_toT6 ((ss_x1 * ss_u2) ^ n))) -
  ss_divL1 (ss_divR2 (ss_toT6 ((ss_x2 * ss_u1) ^ n))) +
  ss_divL1 (ss_divR1 (ss_toT6 ((ss_x2 * ss_u2) ^ n)))

lemma ss_super_cauchy_poly_eq (n : ℕ) :
    let Px := (ss_x1 - ss_y) * (ss_x2 - ss_y)
    let Pu := (ss_u1 - ss_v) * (ss_u2 - ss_v)
    let Rpoly : ℕ → ss_P6 := fun m =>
      Px * Pu * ss_T12_poly m +
      (ss_x1 - ss_y) * (ss_u1 - ss_v) * ss_geomSeq (ss_x1 * ss_u1) m -
      (ss_x1 - ss_y) * (ss_u2 - ss_v) * ss_geomSeq (ss_x1 * ss_u2) m -
      (ss_x2 - ss_y) * (ss_u1 - ss_v) * ss_geomSeq (ss_x2 * ss_u1) m +
      (ss_x2 - ss_y) * (ss_u2 - ss_v) * ss_geomSeq (ss_x2 * ss_u2) m
    ss_conv ss_Dseq Rpoly n = (ss_x1 - ss_x2) * (ss_u1 - ss_u2) * ss_Nseq n :=
  ss_super_cauchy_ring_eq ss_x1 ss_x2 ss_y ss_u1 ss_u2 ss_v n

lemma ss_mulDeltaL_sum {ι : Type*} (s : Finset ι) (f : ι → ss_T6) :
    ss_mulDeltaL (∑ i ∈ s, f i) = ∑ i ∈ s, ss_mulDeltaL (f i) := by
  ext t1 t2
  simp only [ss_mulDeltaL, Finset.sum_apply]
  have hf : (fun s' => ∑ x ∈ s, f x s' t2) = ∑ x ∈ s, (fun s' => f x s' t2) := by
    ext s'; simp [Finset.sum_apply]
  rw [hf, ss_mulDelta_sum, Finset.sum_apply]

lemma ss_mulDeltaR_sum {ι : Type*} (s : Finset ι) (f : ι → ss_T6) :
    ss_mulDeltaR (∑ i ∈ s, f i) = ∑ i ∈ s, ss_mulDeltaR (f i) := by
  ext t1 t2
  simp only [ss_mulDeltaR, Finset.sum_apply]
  have hf : (fun s' => ∑ x ∈ s, f x t1 s') = ∑ x ∈ s, (fun s' => f x t1 s') := by
    ext s'; simp [Finset.sum_apply]
  rw [hf, ss_mulDelta_sum, Finset.sum_apply]

lemma ss_embedL_X : ss_embedL ss_X0 = ss_x1 ∧ ss_embedL ss_X1 = ss_x2 ∧ ss_embedL ss_X2 = ss_y :=
  ⟨MvPolynomial.rename_X ss_idxL 0, MvPolynomial.rename_X ss_idxL 1, MvPolynomial.rename_X ss_idxL 2⟩

lemma ss_embedR_X : ss_embedR ss_X0 = ss_u1 ∧ ss_embedR ss_X1 = ss_u2 ∧ ss_embedR ss_X2 = ss_v :=
  ⟨MvPolynomial.rename_X ss_idxR 0, MvPolynomial.rename_X ss_idxR 1, MvPolynomial.rename_X ss_idxR 2⟩

end
end TothAddCorrProof
