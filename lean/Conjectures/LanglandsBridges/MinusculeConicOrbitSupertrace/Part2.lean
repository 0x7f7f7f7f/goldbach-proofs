import Mathlib
import Conjectures.LanglandsBridges.MinusculeConicOrbitSupertrace.Part1

namespace MinusculeConicHelpers

open scoped Classical

section RepTheory

variable (w : Fin 27 → Fin 6 → ℤ) (m : ℕ)

lemma exists_orth_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℚ (ι → ℚ)) :
    ∃ (k : ℕ) (u : Fin k → W),
      LinearIndependent ℚ (fun i => (u i).1) ∧
      Submodule.span ℚ (Set.range u) = ⊤ ∧
      (∀ i, (u i).1 ⬝ᵥ (u i).1 > 0) ∧
      (∀ i j, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) := by
  have hgen : ∀ (n : ℕ) (V : Submodule ℚ (ι → ℚ)), Module.finrank ℚ V = n →
      ∃ (u : Fin n → V),
        LinearIndependent ℚ (fun i => (u i).1) ∧
        Submodule.span ℚ (Set.range u) = ⊤ ∧
        (∀ i, (u i).1 ⬝ᵥ (u i).1 > 0) ∧
        (∀ i j, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) := by
    intro n
    induction n with
    | zero =>
      intro V hV
      have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hV
      refine ⟨Fin.elim0, linearIndependent_empty_type, ?_, fun i => i.elim0, fun i => i.elim0⟩
      ext ⟨v, hv⟩; simp only [Submodule.mem_top, iff_true]
      have hv0 : v = 0 := by rwa [hbot] at hv
      have : (⟨v, hv⟩ : V) = 0 := Subtype.ext hv0
      rw [this]; exact zero_mem _
    | succ n ih =>
      intro V hV
      have hne_bot : V ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hV; omega
      obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hpos0 : v0 ⬝ᵥ v0 > 0 := by
        have hnn : 0 ≤ ∑ x : ι, v0 x * v0 x := Finset.sum_nonneg fun x _ => mul_self_nonneg _
        by_contra hle; push Not at hle
        have h0 : ∑ x : ι, v0 x * v0 x = 0 := le_antisymm hle hnn
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (v0 x))).mp h0
        exact hv0_ne (funext fun x => mul_self_eq_zero.mp (hall x (Finset.mem_univ x)))
      let V' : Submodule ℚ (ι → ℚ) :=
        mkSub { v ∈ V | v0 ⬝ᵥ v = 0 }
          ⟨zero_mem _, dotProduct_zero _⟩
          (fun ⟨ha, hda⟩ ⟨hb, hdb⟩ => ⟨add_mem ha hb, by rw [dotProduct_add, hda, hdb, zero_add]⟩)
          (fun r v ⟨hv, hd⟩ => ⟨Submodule.smul_mem _ r hv, by rw [dotProduct_smul, hd, smul_zero]⟩)
      let φ : V →ₗ[ℚ] ℚ :=
        { toFun := fun v => v0 ⬝ᵥ v.1
          map_add' := fun a b => dotProduct_add _ _ _
          map_smul' := fun r a => by simp [dotProduct_smul] }
      have hsurj : Function.Surjective φ := fun r =>
        ⟨⟨(r / (v0 ⬝ᵥ v0)) • v0, Submodule.smul_mem _ _ hv0_mem⟩, by
          change v0 ⬝ᵥ ((r / (v0 ⬝ᵥ v0)) • v0) = r
          rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos0)]⟩
      have hker_eq : LinearMap.ker φ = V'.comap V.subtype := by ext v; simp [φ, V']
      have hV'_le : V' ≤ V := fun v hv => hv.1
      have hfin_V' : Module.finrank ℚ V' = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hV] at hrn
        have hker_dim : Module.finrank ℚ (LinearMap.ker φ) = Module.finrank ℚ V' := by
          rw [hker_eq]
          let e : V' ≃ₗ[ℚ] V'.comap V.subtype :=
            { toFun := fun x => ⟨⟨x.1, hV'_le x.2⟩, x.2⟩
              invFun := fun y => ⟨y.1.1, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact e.symm.finrank_eq
        omega
      obtain ⟨u', hli', hspan', hpos', horth'⟩ := ih V' hfin_V'
      let u : Fin (n + 1) → V := Fin.cons ⟨v0, hv0_mem⟩ (fun i => ⟨(u' i).1, hV'_le (u' i).2⟩)
      refine ⟨u, ?_, ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_succ] at hc
        simp only [u, Fin.cons_zero, Fin.cons_succ] at hc
        have hc0 : c 0 = 0 := by
          have hd : v0 ⬝ᵥ (c 0 • v0 + ∑ i : Fin n, c i.succ • (u' i).1) = 0 := by
            rw [hc, dotProduct_zero]
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sum] at hd
          have hsum0 : ∑ i : Fin n, v0 ⬝ᵥ (c i.succ • (u' i).1) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, smul_eq_mul, (u' i).2.2, mul_zero]
          have h0 : c 0 * (v0 ⬝ᵥ v0) = 0 := by linarith
          exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos0)
        rw [hc0, zero_smul, zero_add] at hc
        have hct : ∀ i : Fin n, c i.succ = 0 := (Fintype.linearIndependent_iff.mp hli') (fun i => c i.succ) hc
        intro j; cases j using Fin.cases with
        | zero => exact hc0
        | succ i => exact hct i
      · ext v; simp only [Submodule.mem_top, iff_true]
        let α := (v0 ⬝ᵥ v.1) / (v0 ⬝ᵥ v0)
        have hperp_mem : v.1 - α • v0 ∈ V' :=
          ⟨sub_mem v.2 (Submodule.smul_mem _ _ hv0_mem), by
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos0), sub_self]⟩
        have hmem_span' : (⟨v.1 - α • v0, hperp_mem⟩ : V') ∈ Submodule.span ℚ (Set.range u') := by
          rw [hspan']; exact Submodule.mem_top
        have hlift : (⟨v.1 - α • v0, hV'_le hperp_mem⟩ : V) ∈ Submodule.span ℚ (Set.range u) := by
          have hgen_lift : ∀ x : V', x ∈ Submodule.span ℚ (Set.range u') →
              (⟨x.1, hV'_le x.2⟩ : V) ∈ Submodule.span ℚ (Set.range u) := by
            intro x hx
            induction hx using Submodule.span_induction with
            | mem z hz =>
              obtain ⟨i, rfl⟩ := hz; exact Submodule.subset_span ⟨i.succ, rfl⟩
            | zero => exact zero_mem _
            | add x y _ _ hx hy => exact add_mem hx hy
            | smul r x _ hx => exact Submodule.smul_mem _ r hx
          exact hgen_lift ⟨v.1 - α • v0, hperp_mem⟩ hmem_span'
        have hv_eq : v = α • u 0 + ⟨v.1 - α • v0, hV'_le hperp_mem⟩ := Subtype.ext (by simp [u])
        rw [hv_eq]
        exact add_mem (Submodule.smul_mem _ α (Submodule.subset_span ⟨0, rfl⟩)) hlift
      · intro j; cases j using Fin.cases with
        | zero => exact hpos0
        | succ i => exact hpos' i
      · intro j₁ j₂ hne
        cases j₁ using Fin.cases with
        | zero =>
          cases j₂ using Fin.cases with
          | zero => exact absurd rfl hne
          | succ i => exact (u' i).2.2
        | succ i₁ =>
          cases j₂ using Fin.cases with
          | zero => exact (dotProduct_comm _ _).trans (u' i₁).2.2
          | succ i₂ => exact horth' i₁ i₂ (fun h => hne (congrArg Fin.succ h))
  exact ⟨Module.finrank ℚ W, hgen _ W rfl⟩

lemma vec_dot_self_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℚ) (h : v ⬝ᵥ v = 0) : v = 0 := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (v x))).mp h
  exact funext fun x => mul_self_eq_zero.mp (hall x (Finset.mem_univ x))

lemma mat_mulVec_dot_transpose {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ) (u v : ι → ℚ) :
    u ⬝ᵥ (M.mulVec v) = (M.transpose.mulVec u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

-- Main theorem over ℚ for fixed (w, m): explicit commutant basis with dim = ∑ k_a^2 and transpose trace = ∑ k_a
lemma commutant_basis_Q
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j) :
    let Wts := (Finset.univ : Finset (Fin m → Fin 27)).image (wtW w m)
    let multQ := fun a : Fin 6 → ℤ => Module.finrank ℚ (hwSub w m a)
    let CommQ : Submodule ℚ (Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ) :=
      mkSub { X | ∀ (j : Fin 6) (s : ℤ), (s = 1 ∨ s = -1) →
          lieQ w m j s * X = X * lieQ w m j s }
        (fun _ _ _ => by simp)
        (fun h1 h2 j s hs => by rw [mul_add, add_mul, h1 j s hs, h2 j s hs])
        (fun r X h j s hs => by rw [mul_smul_comm, smul_mul_assoc, h j s hs])
    ∃ (B : (Σ a : ↥Wts, Fin (multQ a.1) × Fin (multQ a.1)) →
        Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ)
      (d : ∀ a : ↥Wts, Fin (multQ a.1) → ℚ),
      (∀ idx, B idx ∈ CommQ) ∧
      LinearIndependent ℚ B ∧
      Submodule.span ℚ (Set.range B) = CommQ ∧
      (∀ a r, d a r > 0) ∧
      (∀ a r s, (B ⟨a, (r, s)⟩).transpose = (d a r / d a s) • B ⟨a, (s, r)⟩) := by
  intro Wts multQ CommQ
  -- Step 1: pick orthogonal ℚ-basis of each hwSub w m a
  have hOB : ∀ a : ↥Wts, ∃ (u : Fin (multQ a.1) → hwSub w m a.1),
      LinearIndependent ℚ (fun r => (u r).1) ∧
      Submodule.span ℚ (Set.range u) = ⊤ ∧
      (∀ r, (u r).1 ⬝ᵥ (u r).1 > 0) ∧
      (∀ r s, r ≠ s → (u r).1 ⬝ᵥ (u s).1 = 0) := by
    intro a
    obtain ⟨k, u, hli, hsp, hpos, horth⟩ := exists_orth_basis (hwSub w m a.1)
    have hk : k = multQ a.1 := by
      have hcard := finrank_span_eq_card (hli.of_comp (hwSub w m a.1).subtype)
      rw [hsp, finrank_top, Fintype.card_fin] at hcard
      exact hcard.symm
    subst hk; exact ⟨u, hli, hsp, hpos, horth⟩
  choose u hu_li hu_span hu_pos hu_orth using hOB
  let d : ∀ a : ↥Wts, Fin (multQ a.1) → ℚ := fun a r => (u a r).1 ⬝ᵥ (u a r).1
  let Idx := Σ a : ↥Wts, Fin (multQ a.1)
  let cycSub (p : Idx) : Submodule ℚ ((Fin m → Fin 27) → ℚ) :=
    Submodule.span ℚ { v | ∃ P ∈ Aq w m, v = P.mulVec (u p.1 p.2).1 }
  have hcyc_mem : ∀ p (P : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ),
      P ∈ Aq w m → P.mulVec (u p.1 p.2).1 ∈ cycSub p :=
    fun p P hP => Submodule.subset_span ⟨P, hP, rfl⟩
  have hcyc_inv : ∀ p (P : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ),
      P ∈ Aq w m → ∀ v ∈ cycSub p, P.mulVec v ∈ cycSub p := by
    intro p P hP v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Q, hQ, rfl⟩ := hx
      rw [Matrix.mulVec_mulVec]; exact hcyc_mem p (P * Q) (mul_mem hP hQ)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
    | smul r x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hx
  -- Step 2: pairwise orthogonality of cycSub p across all p : Idx
  have hcyc_orth : ∀ p q : Idx, p ≠ q → ∀ v₁ ∈ cycSub p, ∀ v₂ ∈ cycSub q, v₁ ⬝ᵥ v₂ = 0 := by
    intro p q hne v₁ hv₁ v₂ hv₂
    induction hv₁ using Submodule.span_induction with
    | mem x₁ hx₁ =>
      obtain ⟨P, hP, rfl⟩ := hx₁
      induction hv₂ using Submodule.span_induction with
      | mem x₂ hx₂ =>
        obtain ⟨Q, hQ, rfl⟩ := hx₂
        rw [dotProduct_comm, mat_mulVec_dot_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
        obtain ⟨c, hc⟩ := shapovalov_factor w m hinj homega hrefl
          (mul_mem (transpose_mem_Aq w m hP) hQ) p.1.1 q.1.1
        rw [hc (u p.1 p.2).1 (u q.1 q.2).1 (u p.1 p.2).2 (u q.1 q.2).2]
        by_cases ha : p.1.1 = q.1.1
        · rw [if_pos ha]
          have ha' : p.1 = q.1 := Subtype.ext ha
          rcases p with ⟨a1, r1⟩; rcases q with ⟨a2, r2⟩
          dsimp at ha' hne; subst ha'
          have hr : r1 ≠ r2 := fun h => hne (by subst h; rfl)
          rw [hu_orth a1 r1 r2 hr, mul_zero]
        · rw [if_neg ha]
      | zero => exact dotProduct_zero _
      | add y₁ y₂ _ _ h1 h2 => rw [dotProduct_add, h1, h2, zero_add]
      | smul r y _ h => rw [dotProduct_smul, h, smul_zero]
    | zero => exact zero_dotProduct _
    | add y₁ y₂ _ _ h1 h2 => rw [add_dotProduct, h1, h2, zero_add]
    | smul r y _ h => rw [smul_dotProduct, h, smul_zero]
  -- Step 3: completeness: ⨆ p, cycSub p = ⊤
  have hcyc_span : (⨆ p : Idx, cycSub p) = ⊤ := by
    let S := ⨆ p : Idx, cycSub p
    let K : Submodule ℚ ((Fin m → Fin 27) → ℚ) :=
      mkSub { v | ∀ s ∈ S, s ⬝ᵥ v = 0 }
        (fun _ _ => dotProduct_zero _)
        (fun h1 h2 s hs => by rw [dotProduct_add, h1 s hs, h2 s hs, zero_add])
        (fun r v h s hs => by rw [dotProduct_smul, h s hs, smul_zero])
    have hS_inv : ∀ P ∈ Aq w m, ∀ s ∈ S, P.mulVec s ∈ S := by
      intro P hP s hs
      have : S ≤ S.comap P.mulVecLin := iSup_le fun p v hv =>
        le_iSup cycSub p (hcyc_inv p P hP v hv)
      exact this hs
    have hK_inv : ∀ P ∈ Aq w m, ∀ v ∈ K, P.mulVec v ∈ K := fun P hP v hv s hs => by
      rw [mat_mulVec_dot_transpose]
      exact hv _ (hS_inv P.transpose (transpose_mem_Aq w m hP) s hs)
    have hK_bot : K = ⊥ := by
      by_contra hne
      obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      -- weight projection of any v ∈ K onto any weight a lies in K!
      have hproj_K : ∀ (v : (Fin m → Fin 27) → ℚ), v ∈ K → ∀ a ∈ Wts,
          (fun x => if wtW w m x = a then v x else 0) ∈ K := by
        intro v hv a ha
        let fac : (Fin 6 → ℤ) → Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ := fun b =>
          if hne : a ≠ b then
            let i0 := Classical.choose (Function.ne_iff.mp hne)
            ((1 : ℚ) / ((a i0 : ℚ) - (b i0 : ℚ))) • (hQ w m i0 - (b i0 : ℚ) • 1)
          else 1
        have hfac_mem : ∀ b, fac b ∈ Aq w m := fun b => by
          dsimp only [fac]; split_ifs with hne
          · exact Subalgebra.smul_mem _ (sub_mem (hQ_mem_Aq w m hinj homega hrefl _)
              (Subalgebra.smul_mem _ (one_mem _) _)) _
          · exact one_mem _
        have hfac_diag : ∀ b, fac b = Matrix.diagonal (fun x =>
            if hne : a ≠ b then
              let i0 := Classical.choose (Function.ne_iff.mp hne)
              ((wtW w m x i0 : ℚ) - (b i0 : ℚ)) / ((a i0 : ℚ) - (b i0 : ℚ))
            else 1) := fun b => by
          dsimp only [fac]; split_ifs with hne
          · ext x y; by_cases hxy : x = y
            · subst hxy; simp [hQ, div_eq_inv_mul]
            · simp [hQ, hxy]
          · ext x y; by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]
        let lagProd : List (Fin 6 → ℤ) → Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ :=
          fun l => l.foldr (fun b acc => fac b * acc) 1
        have hlag_mem : ∀ l : List (Fin 6 → ℤ), lagProd l ∈ Aq w m := fun l => by
          induction l with
          | nil => exact one_mem _
          | cons b bs ih => exact mul_mem (hfac_mem b) ih
        have hlag_diag : ∀ l : List (Fin 6 → ℤ),
            lagProd l = Matrix.diagonal (fun x => (l.map fun b =>
              if hne : a ≠ b then
                let i0 := Classical.choose (Function.ne_iff.mp hne)
                ((wtW w m x i0 : ℚ) - (b i0 : ℚ)) / ((a i0 : ℚ) - (b i0 : ℚ))
              else 1).prod) := fun l => by
          induction l with
          | nil => simp [lagProd, Matrix.diagonal_one]
          | cons b bs ih =>
            change fac b * lagProd bs = _
            rw [hfac_diag b, ih, Matrix.diagonal_mul_diagonal]
            simp [List.map_cons, List.prod_cons]
        let Lag := lagProd (Wts.erase a).toList
        have hLag_mem : Lag ∈ Aq w m := hlag_mem _
        have hLag_diag : Lag = Matrix.diagonal (fun x => if wtW w m x = a then 1 else 0) := by
          dsimp only [Lag]; rw [hlag_diag]
          ext x y; by_cases hxy : x = y
          · subst hxy
            simp only [Matrix.diagonal_apply_eq]
            by_cases hx : wtW w m x = a
            · rw [if_pos hx]
              refine List.prod_eq_one fun r hr => ?_
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
              have hne : a ≠ b := (Finset.mem_erase.mp (Finset.mem_toList.mp hb)).1.symm
              rw [dif_pos hne, hx]
              have hi0 : (a (Classical.choose (Function.ne_iff.mp hne)) : ℚ) -
                  (b (Classical.choose (Function.ne_iff.mp hne)) : ℚ) ≠ 0 :=
                sub_ne_zero.mpr (by exact_mod_cast Classical.choose_spec (Function.ne_iff.mp hne))
              exact div_self hi0
            · rw [if_neg hx]
              have hmem_x : wtW w m x ∈ (Wts.erase a).toList :=
                Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
              have h0_mem : (0 : ℚ) ∈ ((Wts.erase a).toList.map fun b =>
                  if hne : a ≠ b then
                    let i0 := Classical.choose (Function.ne_iff.mp hne)
                    ((wtW w m x i0 : ℚ) - (b i0 : ℚ)) / ((a i0 : ℚ) - (b i0 : ℚ))
                  else 1) :=
                List.mem_map.mpr ⟨wtW w m x, hmem_x, by
                  have hne : a ≠ wtW w m x := Ne.symm hx
                  rw [dif_pos hne]; dsimp only; rw [sub_self, zero_div]⟩
              exact List.prod_eq_zero h0_mem
          · simp [hxy]
        have hmul_eq : Lag.mulVec v = fun x => if wtW w m x = a then v x else 0 := by
          rw [hLag_diag]; funext x; simp [Matrix.mulVec_diagonal]
        rw [← hmul_eq]; exact hK_inv Lag hLag_mem v hv
      -- pick maximal ht weight a with a nonzero weight vector in K!
      let Supp := Wts.filter fun a => ∃ v ∈ K, isWt w m a v ∧ v ≠ 0
      have hSupp_ne : Supp.Nonempty := by
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hv0_ne
        let wx := wtW w m x
        let px : (Fin m → Fin 27) → ℚ := fun z => if wtW w m z = wx then v0 z else 0
        refine ⟨wx, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
          px, hproj_K v0 hv0_mem wx (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
          fun z hz => by dsimp only [px] at hz; split_ifs at hz with h; exact h; exact absurd rfl hz,
          fun h0 => hx (by simpa [px, wx] using congrFun h0 x)⟩⟩
      obtain ⟨amax, hamax_mem, hamax_max⟩ := Finset.exists_max_image Supp ht hSupp_ne
      obtain ⟨vmax, hvmax_K, hvmax_wt, hvmax_ne⟩ := (Finset.mem_filter.mp hamax_mem).2
      have hvmax_hw : vmax ∈ hwSub w m amax := by
        refine ⟨fun i => ?_, hvmax_wt⟩
        by_contra hne0
        have he_K : (eQ w m i).mulVec vmax ∈ K := hK_inv (eQ w m i) (eQ_mem_Aq w m i) vmax hvmax_K
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hne0
        have he_wt : isWt w m (fun k => amax k + Ctn0 i k) ((eQ w m i).mulVec vmax) := fun z hz => by
          simp only [Matrix.mulVec, dotProduct] at hz
          obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
          have hsh := lieQ_wt_shift w m i 1 z y (left_ne_zero_of_mul hy)
          have hvy : wtW w m y = amax := hvmax_wt y (right_ne_zero_of_mul hy)
          funext k; rw [hsh k, hvy]; ring
        have hx_wt : wtW w m x = fun k => amax k + Ctn0 i k := he_wt x hx
        have hmem_s : (fun k => amax k + Ctn0 i k) ∈ Supp :=
          Finset.mem_filter.mpr ⟨hx_wt ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x),
            (eQ w m i).mulVec vmax, he_K, he_wt, hne0⟩
        have hle := hamax_max _ hmem_s
        rw [ht_add, ht_Ctn0] at hle; omega
      have hmem_S : vmax ∈ S := by
        let a' : ↥Wts := ⟨amax, (Finset.mem_filter.mp hamax_mem).1⟩
        have hv_sp : (⟨vmax, hvmax_hw⟩ : hwSub w m a'.1) ∈ Submodule.span ℚ (Set.range (u a')) := by
          rw [hu_span a']; exact Submodule.mem_top
        have hlift : vmax ∈ ⨆ r : Fin (multQ a'.1), cycSub ⟨a', r⟩ := by
          have hgen_lift : ∀ z : hwSub w m a'.1, z ∈ Submodule.span ℚ (Set.range (u a')) →
              z.1 ∈ ⨆ r : Fin (multQ a'.1), cycSub ⟨a', r⟩ := by
            intro z hz
            induction hz using Submodule.span_induction with
            | mem y hy =>
              obtain ⟨r, rfl⟩ := hy
              exact le_iSup (fun r : Fin (multQ a'.1) => cycSub ⟨a', r⟩) r
                (by simpa using hcyc_mem ⟨a', r⟩ 1 (one_mem _))
            | zero => exact zero_mem _
            | add x y _ _ hx hy => exact add_mem hx hy
            | smul r x _ hx => exact Submodule.smul_mem _ r hx
          exact hgen_lift ⟨vmax, hvmax_hw⟩ hv_sp
        exact iSup_le (fun r : Fin (multQ a'.1) => le_iSup cycSub ⟨a', r⟩) hlift
      exact hvmax_ne (vec_dot_self_eq_zero vmax (hvmax_K vmax hmem_S))
    -- From K = ⊥, deduce S = ⊤ using orthogonal complement in finite-dimensional ℚ-space
    have hS_eq : S = ⊤ := by
      by_contra hne_top
      have hlt : Module.finrank ℚ S < Module.finrank ℚ ((Fin m → Fin 27) → ℚ) :=
        Submodule.finrank_lt hne_top
      let f : ((Fin m → Fin 27) → ℚ) →ₗ[ℚ] (S →ₗ[ℚ] ℚ) :=
        { toFun := fun v =>
            { toFun := fun s => s.1 ⬝ᵥ v
              map_add' := fun a b => add_dotProduct _ _ _
              map_smul' := fun r a => by simp [smul_dotProduct] }
          map_add' := fun a b => LinearMap.ext fun s => dotProduct_add _ _ _
          map_smul' := fun r a => LinearMap.ext fun s => by simp [dotProduct_smul] }
      have hker : LinearMap.ker f = K := by ext v; simp [f, K, LinearMap.ext_iff]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hker, hK_bot, finrank_bot] at hrn
      have hle : Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ (S →ₗ[ℚ] ℚ) :=
        Submodule.finrank_le _
      have hdual : Module.finrank ℚ (S →ₗ[ℚ] ℚ) = Module.finrank ℚ S := by
        exact Subspace.dual_finrank_eq
      omega
    exact hS_eq
  -- Step 4: Construct B ⟨a, (r, s)⟩ via orthogonal projection + direct sum decomposition!
  have hcyc_map : ∀ (a : ↥Wts) (r s : Fin (multQ a.1)),
      ∃ T : ((Fin m → Fin 27) → ℚ) →ₗ[ℚ] ((Fin m → Fin 27) → ℚ),
        (∀ P ∈ Aq w m, T (P.mulVec (u a s).1) = P.mulVec (u a r).1) ∧
        (∀ q : Idx, q ≠ ⟨a, s⟩ → ∀ v ∈ cycSub q, T v = 0) ∧
        (∀ v, T v ∈ cycSub ⟨a, r⟩) := by
    intro a r s
    obtain ⟨k, b, _, hb_sp, hb_pos, hb_orth⟩ := exists_orth_basis (cycSub ⟨a, s⟩)
    have hpartner : ∀ v ∈ cycSub ⟨a, s⟩, ∃ v' ∈ cycSub ⟨a, r⟩,
        ∀ Q ∈ Aq w m, (Q.mulVec (u a r).1) ⬝ᵥ v' = (d a r / d a s) * ((Q.mulVec (u a s).1) ⬝ᵥ v) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, rfl⟩ := hx
        refine ⟨P.mulVec (u a r).1, hcyc_mem ⟨a, r⟩ P hP, fun Q hQ => ?_⟩
        obtain ⟨c, hc⟩ := shapovalov_factor w m hinj homega hrefl
          (mul_mem (transpose_mem_Aq w m hQ) hP) a.1 a.1
        have hdot_QP : ∀ x y : (Fin m → Fin 27) → ℚ,
            (Q.mulVec x) ⬝ᵥ (P.mulVec y) = x ⬝ᵥ ((Q.transpose * P).mulVec y) := fun x y => by
          rw [dotProduct_comm, mat_mulVec_dot_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
        rw [hdot_QP, hdot_QP,
            hc (u a r).1 (u a r).1 (u a r).2 (u a r).2,
            hc (u a s).1 (u a s).1 (u a s).2 (u a s).2,
            if_pos rfl, if_pos rfl]
        have hds : d a s ≠ 0 := ne_of_gt (hu_pos a s)
        change c * d a r = (d a r / d a s) * (c * d a s)
        field_simp [hds]
      | zero => exact ⟨0, zero_mem _, fun _ _ => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', hx', hdx⟩ := hx; obtain ⟨y', hy', hdy⟩ := hy
        exact ⟨x' + y', add_mem hx' hy', fun Q hQ => by
          rw [dotProduct_add, dotProduct_add, hdx Q hQ, hdy Q hQ, mul_add]⟩
      | smul c x _ hx =>
        obtain ⟨x', hx', hdx⟩ := hx
        exact ⟨c • x', Submodule.smul_mem _ c hx', fun Q hQ => by
          rw [dotProduct_smul, dotProduct_smul, hdx Q hQ]; simp [smul_eq_mul]; ring⟩
    have huniq_r : ∀ v₁ ∈ cycSub ⟨a, r⟩, ∀ v₂ ∈ cycSub ⟨a, r⟩,
        (∀ Q ∈ Aq w m, (Q.mulVec (u a r).1) ⬝ᵥ v₁ = (Q.mulVec (u a r).1) ⬝ᵥ v₂) → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ hdot
      have h0 : ∀ z ∈ cycSub ⟨a, r⟩, z ⬝ᵥ (v₁ - v₂) = 0 := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem x hx => obtain ⟨Q, hQ, rfl⟩ := hx; rw [dotProduct_sub, hdot Q hQ, sub_self]
        | zero => exact zero_dotProduct _
        | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, zero_add]
        | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
      exact sub_eq_zero.mp (vec_dot_self_eq_zero _ (h0 (v₁ - v₂) (sub_mem hv₁ hv₂)))
    choose b' hb'_mem hb'_dot using fun i : Fin k => hpartner (b i).1 (b i).2
    let T : ((Fin m → Fin 27) → ℚ) →ₗ[ℚ] ((Fin m → Fin 27) → ℚ) :=
      { toFun := fun v => ∑ i : Fin k, (((b i).1 ⬝ᵥ v) / ((b i).1 ⬝ᵥ (b i).1)) • b' i
        map_add' := fun x y => by
          simp only [dotProduct_add, add_div, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_smul, Finset.smul_sum,
            RingHom.id_apply] }
    have hT_mem : ∀ v, T v ∈ cycSub ⟨a, r⟩ := fun v => by
      change (∑ i : Fin k, (((b i).1 ⬝ᵥ v) / ((b i).1 ⬝ᵥ (b i).1)) • b' i) ∈ cycSub ⟨a, r⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb'_mem i)
    have hT_zero : ∀ q : Idx, q ≠ ⟨a, s⟩ → ∀ v ∈ cycSub q, T v = 0 := fun q hq v hv => by
      change (∑ i : Fin k, (((b i).1 ⬝ᵥ v) / ((b i).1 ⬝ᵥ (b i).1)) • b' i) = 0
      exact Finset.sum_eq_zero fun i _ => by
        rw [hcyc_orth ⟨a, s⟩ q (Ne.symm hq) (b i).1 (b i).2 v hv, zero_div, zero_smul]
    have hT_dot : ∀ v ∈ cycSub ⟨a, s⟩, ∀ Q ∈ Aq w m,
        (Q.mulVec (u a r).1) ⬝ᵥ T v = (d a r / d a s) * ((Q.mulVec (u a s).1) ⬝ᵥ v) := by
      intro v hv Q hQ
      have hproj_eq : ∑ i : Fin k, (((b i).1 ⬝ᵥ v) / ((b i).1 ⬝ᵥ (b i).1)) • (b i).1 = v := by
        have hv_sp : (⟨v, hv⟩ : cycSub ⟨a, s⟩) ∈ Submodule.span ℚ (Set.range b) := by
          rw [hb_sp]; exact Submodule.mem_top
        have hfix : ∀ x : cycSub ⟨a, s⟩, x ∈ Submodule.span ℚ (Set.range b) →
            ∑ i : Fin k, (((b i).1 ⬝ᵥ x.1) / ((b i).1 ⬝ᵥ (b i).1)) • (b i).1 = x.1 := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨j, rfl⟩ := hz
            rw [Finset.sum_eq_single j]
            · rw [div_self (ne_of_gt (hb_pos j)), one_smul]
            · intro i _ hij; rw [hb_orth i j hij, zero_div, zero_smul]
            · intro h; exact absurd (Finset.mem_univ j) h
          | zero => simp
          | add x y _ _ hx hy =>
            simp only [Submodule.coe_add, dotProduct_add, add_div, add_smul, Finset.sum_add_distrib, hx, hy]
          | smul c x _ hx =>
            simp only [Submodule.coe_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_smul,
              ← Finset.smul_sum, hx]
        exact hfix ⟨v, hv⟩ hv_sp
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dotProduct_sum, Finset.sum_congr rfl fun i _ => by
        rw [dotProduct_smul, smul_eq_mul, hb'_dot i Q hQ]]
      conv_rhs => rw [← hproj_eq]
      rw [dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul]; ring
    refine ⟨T, fun P hP => ?_, hT_zero, hT_mem⟩
    refine huniq_r _ (hT_mem _) _ (hcyc_mem ⟨a, r⟩ P hP) fun Q hQ => ?_
    rw [hT_dot _ (hcyc_mem ⟨a, s⟩ P hP) Q hQ]
    obtain ⟨c, hc⟩ := shapovalov_factor w m hinj homega hrefl
      (mul_mem (transpose_mem_Aq w m hQ) hP) a.1 a.1
    have hdot_QP : ∀ x y : (Fin m → Fin 27) → ℚ,
        (Q.mulVec x) ⬝ᵥ (P.mulVec y) = x ⬝ᵥ ((Q.transpose * P).mulVec y) := fun x y => by
      rw [dotProduct_comm, mat_mulVec_dot_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hdot_QP, hdot_QP,
        hc (u a s).1 (u a s).1 (u a s).2 (u a s).2,
        hc (u a r).1 (u a r).1 (u a r).2 (u a r).2,
        if_pos rfl, if_pos rfl]
    have hds : d a s ≠ 0 := ne_of_gt (hu_pos a s)
    change (d a r / d a s) * (c * d a s) = c * d a r
    field_simp [hds]
  choose Tmap hT_app hT_zero hT_mem using hcyc_map
  let B : (Σ a : ↥Wts, Fin (multQ a.1) × Fin (multQ a.1)) →
      Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ :=
    fun ⟨a, ⟨r, s⟩⟩ => LinearMap.toMatrix' (Tmap a r s)
  have hB_mulVec : ∀ a r s v, (B ⟨a, (r, s)⟩).mulVec v = Tmap a r s v := fun a r s v => by
    change Matrix.toLin' (LinearMap.toMatrix' (Tmap a r s)) v = Tmap a r s v
    rw [Matrix.toLin'_toMatrix']
  have hmat_ext_cyc : ∀ (X Y : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ),
      (∀ (a : ↥Wts) (t : Fin (multQ a.1)) (P : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ),
        P ∈ Aq w m → X.mulVec (P.mulVec (u a t).1) = Y.mulVec (P.mulVec (u a t).1)) →
      X = Y := by
    intro X Y h
    have hker : ∀ v, v ∈ (⨆ p : Idx, cycSub p) → X.mulVec v = Y.mulVec v := by
      have : (⨆ p : Idx, cycSub p) ≤ LinearMap.ker (X.mulVecLin - Y.mulVecLin) :=
        iSup_le fun p v hv => by
          induction hv using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨P, hP, rfl⟩ := hx
            change X.mulVec _ - Y.mulVec _ = 0
            exact sub_eq_zero.mpr (h p.1 p.2 P hP)
          | zero => simp
          | add x y _ _ hx hy => exact add_mem hx hy
          | smul c x _ hx => exact Submodule.smul_mem _ c hx
      intro v hv; exact sub_eq_zero.mp (this hv)
    apply Matrix.ext_of_mulVec_single
    intro x; exact hker _ (by rw [hcyc_span]; exact Submodule.mem_top)
  have hB_mem : ∀ idx, B idx ∈ CommQ := by
    rintro ⟨a, ⟨r, s⟩⟩ j c hc
    have hAq_mem : lieQ w m j c ∈ Aq w m := by
      rcases hc with rfl | rfl
      · exact eQ_mem_Aq w m j
      · exact fQ_mem_Aq w m j
    refine hmat_ext_cyc _ _ fun b t P hP => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB_mulVec, hB_mulVec]
    have hLP : (lieQ w m j c).mulVec (P.mulVec (u b t).1) = (lieQ w m j c * P).mulVec (u b t).1 :=
      Matrix.mulVec_mulVec (u b t).1 (lieQ w m j c) P
    rw [hLP]
    by_cases hbt : (⟨b, t⟩ : Idx) = ⟨a, s⟩
    · rcases hbt with ⟨rfl, rfl⟩
      rw [hT_app a r s P hP, hT_app a r s (lieQ w m j c * P) (mul_mem hAq_mem hP),
          Matrix.mulVec_mulVec]
    · rw [hT_zero a r s ⟨b, t⟩ hbt _ (hcyc_mem ⟨b, t⟩ P hP), Matrix.mulVec_zero,
          hT_zero a r s ⟨b, t⟩ hbt _ (hcyc_mem ⟨b, t⟩ (lieQ w m j c * P) (mul_mem hAq_mem hP))]
  refine ⟨B, d, hB_mem, ?_, ?_, hu_pos, ?_⟩
  · -- LinearIndependent ℚ B
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro ⟨a, ⟨r, s⟩⟩
    have hv0 : (∑ idx, c idx • B idx).mulVec (u a s).1 = 0 := by rw [hc, Matrix.zero_mulVec]
    rw [Matrix.sum_mulVec] at hv0
    have hsimp : ∑ idx : Σ a' : ↥Wts, Fin (multQ a'.1) × Fin (multQ a'.1),
        (c idx • B idx).mulVec (u a s).1 =
        ∑ r' : Fin (multQ a.1), c ⟨a, (r', s)⟩ • (u a r').1 := by
      have hterm : ∀ idx : Σ a' : ↥Wts, Fin (multQ a'.1) × Fin (multQ a'.1),
          (c idx • B idx).mulVec (u a s).1 =
          if (⟨idx.1, idx.2.2⟩ : Idx) = ⟨a, s⟩ then c idx • (u idx.1 idx.2.1).1 else 0 := by
        rintro ⟨a', ⟨r', s'⟩⟩
        rw [Matrix.smul_mulVec, hB_mulVec]
        by_cases h : (⟨a', s'⟩ : Idx) = ⟨a, s⟩
        · rcases h with ⟨rfl, rfl⟩
          rw [if_pos rfl, show (u a s).1 = (1 : Matrix (Fin m → Fin 27) (Fin m → Fin 27) ℚ).mulVec (u a s).1 by simp,
              hT_app a r' s 1 (one_mem _), Matrix.one_mulVec]
        · rw [if_neg h]
          have hne : (⟨a, s⟩ : Idx) ≠ ⟨a', s'⟩ := Ne.symm h
          have hu_mem : (u a s).1 ∈ cycSub ⟨a, s⟩ := by
            simpa using hcyc_mem ⟨a, s⟩ 1 (one_mem _)
          rw [hT_zero a' r' s' ⟨a, s⟩ hne _ hu_mem, smul_zero]
      simp_rw [hterm]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'
          have hne : (⟨a, s'⟩ : Idx) ≠ ⟨a, s⟩ := fun heq => hs' (eq_of_heq (Sigma.ext_iff.mp heq).2)
          rw [if_neg hne]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun p _ => by
          have hne : (⟨a', p.2⟩ : Idx) ≠ ⟨a, s⟩ := fun heq => ha' (Sigma.ext_iff.mp heq).1
          rw [if_neg hne]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsimp] at hv0
    exact (Fintype.linearIndependent_iff.mp (hu_li a)) (fun r' => c ⟨a, (r', s)⟩) hv0 r
  · -- Span B = CommQ
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩; exact hB_mem idx
    · intro X hX
      have hcomm_Aq : ∀ P ∈ Aq w m, P * X = X * P := by
        intro P hP
        induction hP using Algebra.adjoin_induction with
        | mem A hA =>
          rcases hA with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact hX j 1 (Or.inl rfl)
          · exact hX j (-1) (Or.inr rfl)
        | algebraMap r => simp [Algebra.commutes]
        | add A B _ _ ihA ihB => rw [add_mul, mul_add, ihA, ihB]
        | mul A B _ _ ihA ihB => rw [mul_assoc, ihB, ← mul_assoc, ihA, mul_assoc]
      have hX_hw : ∀ (a : ↥Wts) (s : Fin (multQ a.1)), X.mulVec (u a s).1 ∈ hwSub w m a.1 := by
        intro a s
        refine ⟨fun i => ?_, fun x hx => ?_⟩
        · rw [Matrix.mulVec_mulVec, hcomm_Aq _ (eQ_mem_Aq w m i), ← Matrix.mulVec_mulVec,
              (u a s).2.1 i, Matrix.mulVec_zero]
        · have hwt_eq : ∀ i : Fin 6, (wtW w m x i : ℚ) * (X.mulVec (u a s).1) x =
              (a.1 i : ℚ) * (X.mulVec (u a s).1) x := fun i => by
            have := congrFun (show (hQ w m i).mulVec (X.mulVec (u a s).1) = (a.1 i : ℚ) • X.mulVec (u a s).1 by
              rw [Matrix.mulVec_mulVec, hcomm_Aq _ (hQ_mem_Aq w m hinj homega hrefl i),
                  ← Matrix.mulVec_mulVec, hQ_mulVec_of_isWt w m (u a s).2.2 i, Matrix.mulVec_smul]) x
            simpa [hQ, Matrix.mulVec_diagonal] using this
          funext i; have hi := (mul_eq_mul_right_iff.mp (hwt_eq i)).resolve_right hx
          exact_mod_cast hi
      have hcoeff : ∀ (a : ↥Wts) (s : Fin (multQ a.1)),
          ∃ c : Fin (multQ a.1) → ℚ, X.mulVec (u a s).1 = ∑ r, c r • (u a r).1 := by
        intro a s
        let c : Fin (multQ a.1) → ℚ := fun r => ((u a r).1 ⬝ᵥ X.mulVec (u a s).1) / d a r
        refine ⟨c, ?_⟩
        have hmem : (⟨X.mulVec (u a s).1, hX_hw a s⟩ : hwSub w m a.1) ∈ Submodule.span ℚ (Set.range (u a)) := by
          rw [hu_span a]; exact Submodule.mem_top
        have hfix : ∀ z : hwSub w m a.1, z ∈ Submodule.span ℚ (Set.range (u a)) →
            z.1 = ∑ r, ((u a r).1 ⬝ᵥ z.1 / d a r) • (u a r).1 := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j, rfl⟩ := hy
            rw [Finset.sum_eq_single j]
            · rw [div_self (ne_of_gt (hu_pos a j)), one_smul]
            · intro r _ hr; rw [hu_orth a r j hr, zero_div, zero_smul]
            · intro h; exact absurd (Finset.mem_univ j) h
          | zero => simp
          | add x y _ _ hx hy =>
            simp only [Submodule.coe_add, dotProduct_add, add_div, add_smul, Finset.sum_add_distrib, ← hx, ← hy]
          | smul r x _ hx =>
            simp only [Submodule.coe_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_smul,
              ← Finset.smul_sum, ← hx]
        exact hfix ⟨X.mulVec (u a s).1, hX_hw a s⟩ hmem
      choose α hα using hcoeff
      have hX_eq : X = ∑ idx : Σ a : ↥Wts, Fin (multQ a.1) × Fin (multQ a.1),
          α idx.1 idx.2.2 idx.2.1 • B idx := by
        refine hmat_ext_cyc _ _ fun a s P hP => ?_
        rw [Matrix.mulVec_mulVec, ← hcomm_Aq P hP, ← Matrix.mulVec_mulVec, hα a s, Matrix.mulVec_sum]
        rw [Matrix.sum_mulVec]
        symm
        have hterm : ∀ idx : Σ a' : ↥Wts, Fin (multQ a'.1) × Fin (multQ a'.1),
            (α idx.1 idx.2.2 idx.2.1 • B idx).mulVec (P.mulVec (u a s).1) =
            if (⟨idx.1, idx.2.2⟩ : Idx) = ⟨a, s⟩ then α idx.1 idx.2.2 idx.2.1 • P.mulVec (u idx.1 idx.2.1).1 else 0 := by
          rintro ⟨a', ⟨r', s'⟩⟩
          rw [Matrix.smul_mulVec, hB_mulVec]
          by_cases h : (⟨a', s'⟩ : Idx) = ⟨a, s⟩
          · rcases h with ⟨rfl, rfl⟩
            rw [if_pos rfl, hT_app a r' s P hP]
          · rw [if_neg h]
            have hne : (⟨a, s⟩ : Idx) ≠ ⟨a', s'⟩ := Ne.symm h
            rw [hT_zero a' r' s' ⟨a, s⟩ hne _ (hcyc_mem ⟨a, s⟩ P hP), smul_zero]
        simp_rw [hterm]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_eq_single s]
          · simp [Matrix.mulVec_smul]
          · intro s' _ hs'
            have hne : (⟨a, s'⟩ : Idx) ≠ ⟨a, s⟩ := fun heq => hs' (eq_of_heq (Sigma.ext_iff.mp heq).2)
            rw [if_neg hne]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun p _ => by
            have hne : (⟨a', p.2⟩ : Idx) ≠ ⟨a, s⟩ := fun heq => ha' (Sigma.ext_iff.mp heq).1
            rw [if_neg hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hX_eq]
      exact Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · -- Transpose formula: (B ⟨a, (r, s)⟩).transpose = (d a r / d a s) • B ⟨a, (s, r)⟩
    intro a r s
    have hdot_eq : ∀ v₁ v₂, v₁ ⬝ᵥ ((B ⟨a, (r, s)⟩).transpose.mulVec v₂) =
        v₁ ⬝ᵥ (((d a r / d a s) • B ⟨a, (s, r)⟩).mulVec v₂) := by
      have hgen : ∀ p q : Idx, ∀ v₁ ∈ cycSub p, ∀ v₂ ∈ cycSub q,
          v₁ ⬝ᵥ ((B ⟨a, (r, s)⟩).transpose.mulVec v₂) =
          v₁ ⬝ᵥ (((d a r / d a s) • B ⟨a, (s, r)⟩).mulVec v₂) := by
        intro p q v₁ hv₁ v₂ hv₂
        induction hv₁ using Submodule.span_induction with
        | mem x₁ hx₁ =>
          obtain ⟨P, hP, rfl⟩ := hx₁
          induction hv₂ using Submodule.span_induction with
          | mem x₂ hx₂ =>
            obtain ⟨Q, hQ, rfl⟩ := hx₂
            rw [mat_mulVec_dot_transpose, Matrix.transpose_transpose,
                hB_mulVec, Matrix.smul_mulVec, hB_mulVec, dotProduct_smul, smul_eq_mul]
            by_cases h1 : p = ⟨a, s⟩
            · subst h1
              by_cases h2 : q = ⟨a, r⟩
              · subst h2
                dsimp only
                rw [hT_app a r s P hP, hT_app a s r Q hQ]
                obtain ⟨c, hc⟩ := shapovalov_factor w m hinj homega hrefl
                  (mul_mem (transpose_mem_Aq w m hP) hQ) a.1 a.1
                have hdot_PQ : ∀ x y : (Fin m → Fin 27) → ℚ,
                    (P.mulVec x) ⬝ᵥ (Q.mulVec y) = x ⬝ᵥ ((P.transpose * Q).mulVec y) := fun x y => by
                  rw [dotProduct_comm, mat_mulVec_dot_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
                rw [hdot_PQ, hdot_PQ,
                    hc (u a r).1 (u a r).1 (u a r).2 (u a r).2,
                    hc (u a s).1 (u a s).1 (u a s).2 (u a s).2,
                    if_pos rfl, if_pos rfl]
                have hds : d a s ≠ 0 := ne_of_gt (hu_pos a s)
                change c * d a r = (d a r / d a s) * (c * d a s)
                field_simp [hds]
              · dsimp only
                rw [hT_app a r s P hP, hT_zero a s r q h2 _ (hcyc_mem q Q hQ), dotProduct_zero, mul_zero,
                    hcyc_orth ⟨a, r⟩ q (Ne.symm h2) _ (hcyc_mem ⟨a, r⟩ P hP) _ (hcyc_mem q Q hQ)]
            · rw [hT_zero a r s p h1 _ (hcyc_mem p P hP), zero_dotProduct]
              by_cases h2 : q = ⟨a, r⟩
              · subst h2
                dsimp only
                rw [hT_app a s r Q hQ,
                    hcyc_orth p ⟨a, s⟩ h1 _ (hcyc_mem p P hP) _ (hcyc_mem ⟨a, s⟩ Q hQ), mul_zero]
              · rw [hT_zero a s r q h2 _ (hcyc_mem q Q hQ), dotProduct_zero, mul_zero]
          | zero => simp
          | add y₁ y₂ _ _ h1 h2 => rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add, h1, h2]
          | smul c y _ h => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, h]
        | zero => simp
        | add y₁ y₂ _ _ h1 h2 => rw [add_dotProduct, add_dotProduct, h1, h2]
        | smul c y _ h => rw [smul_dotProduct, smul_dotProduct, h]
      intro v₁ v₂
      have hv1_sp : v₁ ∈ (⨆ p : Idx, cycSub p) := by rw [hcyc_span]; exact Submodule.mem_top
      have hv2_sp : v₂ ∈ (⨆ q : Idx, cycSub q) := by rw [hcyc_span]; exact Submodule.mem_top
      have h1 : (⨆ p : Idx, cycSub p) ≤
          mkSub { x | x ⬝ᵥ ((B ⟨a, (r, s)⟩).transpose.mulVec v₂) =
              x ⬝ᵥ (((d a r / d a s) • B ⟨a, (s, r)⟩).mulVec v₂) }
            (by simp)
            (fun hx hy => by
              change _ = _ at hx hy ⊢
              rw [add_dotProduct, add_dotProduct, hx, hy])
            (fun c x hx => by
              change _ = _ at hx ⊢
              rw [smul_dotProduct, smul_dotProduct, hx]) :=
        iSup_le fun p x hx => by
          have h2 : (⨆ q : Idx, cycSub q) ≤
              mkSub { y | x ⬝ᵥ ((B ⟨a, (r, s)⟩).transpose.mulVec y) =
                  x ⬝ᵥ (((d a r / d a s) • B ⟨a, (s, r)⟩).mulVec y) }
                (by simp)
                (fun h1 h2 => by
                  change _ = _ at h1 h2 ⊢
                  rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add, h1, h2])
                (fun c y hy => by
                  change _ = _ at hy ⊢
                  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, hy]) :=
            iSup_le fun q y hy => hgen p q x hx y hy
          exact h2 hv2_sp
      exact h1 hv1_sp
    ext x y
    have := hdot_eq (Pi.single x 1) (Pi.single y 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this

-- Cycle contraction along a single transitive permutation
lemma trace_cycle_contraction {E : Type*} [CommRing E] {d b : ℕ}
    (mark : Fin d) (τ : Equiv.Perm (Fin d))
    (htrans : ∀ x y : Fin d, ∃ a : ℕ, (τ ^ a) x = y)
    (A : Matrix (Fin b) (Fin b) E) :
    (∑ f : Fin d → Fin b,
      ∏ j : Fin d,
        if j = mark then A (f j) (f (τ j))
        else if f j = f (τ j) then (1 : E) else 0) = A.trace := by
  by_cases hd0 : d = 0
  · subst hd0; exact mark.elim0
  have hconst_of_ne : ∀ f : Fin d → Fin b,
      (∀ j : Fin d, j ≠ mark → f j = f (τ j)) →
      ∀ x : Fin d, f x = f mark := by
    intro f hfix x
    have hback : ∀ (y : Fin d), ∃ n : ℕ, (τ⁻¹ ^ n) mark = y := by
      intro y; obtain ⟨n, hn⟩ := htrans y mark
      refine ⟨n, ?_⟩
      rw [← hn, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have hwalk : ∀ k : ℕ, (∀ m : ℕ, 1 ≤ m → m ≤ k → (τ⁻¹ ^ m) mark ≠ mark) →
        f ((τ⁻¹ ^ k) mark) = f mark := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hne : (τ⁻¹ ^ (k + 1)) mark ≠ mark := hk (k + 1) (by omega) le_rfl
        have heq := hfix _ hne
        have hτ : τ ((τ⁻¹ ^ (k + 1)) mark) = (τ⁻¹ ^ k) mark := by
          rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel,
              Equiv.Perm.one_apply]
        rw [heq, hτ]
        exact ih (fun m h1 h2 => hk m h1 (by omega))
    -- Wait: take minimal n with (τ⁻¹ ^ n) mark = x; for 1 ≤ m ≤ n, if (τ⁻¹ ^ m) mark = mark then (τ⁻¹ ^ (n-m)) mark = x!
    let n0 := Nat.find (hback x)
    have hn0 : (τ⁻¹ ^ n0) mark = x := Nat.find_spec (hback x)
    rw [← hn0]
    refine hwalk n0 fun m hm1 hmn heq => ?_
    have hlt : n0 - m < n0 := by omega
    have hhit : (τ⁻¹ ^ (n0 - m)) mark = x := by
      calc (τ⁻¹ ^ (n0 - m)) mark = (τ⁻¹ ^ (n0 - m)) ((τ⁻¹ ^ m) mark) := by rw [heq]
        _ = (τ⁻¹ ^ ((n0 - m) + m)) mark := by rw [← Equiv.Perm.mul_apply, ← pow_add]
        _ = (τ⁻¹ ^ n0) mark := by rw [Nat.sub_add_cancel hmn]
        _ = x := hn0
    exact Nat.find_min (hback x) hlt hhit
  have hterm : ∀ f : Fin d → Fin b,
      (∏ j : Fin d,
        if j = mark then A (f j) (f (τ j))
        else if f j = f (τ j) then (1 : E) else 0) =
      if ∀ x : Fin d, f x = f mark then A (f mark) (f mark) else 0 := by
    intro f
    by_cases hconst : ∀ x : Fin d, f x = f mark
    · rw [if_pos hconst]
      rw [Finset.prod_eq_single mark]
      · rw [if_pos rfl, hconst (τ mark)]
      · intro j _ hj; rw [if_neg hj, hconst j, hconst (τ j), if_pos rfl]
      · intro h; exact absurd (Finset.mem_univ mark) h
    · rw [if_neg hconst]
      have hne_ex : ∃ j : Fin d, j ≠ mark ∧ f j ≠ f (τ j) := by
        by_contra hall; push Not at hall
        exact hconst (hconst_of_ne f hall)
      obtain ⟨j, hjm, hfj⟩ := hne_ex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hjm, if_neg hfj])
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  rw [Matrix.trace]
  symm
  refine Finset.sum_nbij (fun c : Fin b => fun _ : Fin d => c)
    (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (fun c₁ _ c₂ _ h => congrFun h mark)
    (fun f hf => ⟨f mark, Finset.mem_univ _, funext fun x => ((Finset.mem_filter.mp hf).2 x).symm⟩)
    (fun c _ => rfl)

lemma finrank_hwSub_eq_E {E : Type} [Field E] [CharZero E]
    (w : Fin 27 → Fin 6 → ℤ) (mi : ℕ) (a : Fin 6 → ℤ) :
    let ι : ℚ →+* E := Rat.castHom E
    Module.finrank E (Submodule.span E {v : (Fin mi → Fin 27) → E |
        (∀ j : Fin 6, ((lieQ w mi j 1).map ι).mulVec v = 0) ∧
        (∀ x : Fin mi → Fin 27, v x ≠ 0 → wtW w mi x = a)}) =
      Module.finrank ℚ (hwSub w mi a) := by
  intro ι
  let Ridx := (Fin 6 × (Fin mi → Fin 27)) ⊕ (Fin mi → Fin 27)
  let M : Matrix Ridx (Fin mi → Fin 27) ℚ := Matrix.of fun row col =>
    match row with
    | Sum.inl (j, x) => eQ w mi j x col
    | Sum.inr x => if wtW w mi col ≠ a ∧ col = x then 1 else 0
  have hkerQ : LinearMap.ker (Matrix.toLin' M) = hwSub w mi a := by
    ext v; constructor
    · intro hv
      refine ⟨fun j => funext fun x => ?_, fun x hx => ?_⟩
      · have h0 := congrFun hv (Sum.inl (j, x))
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, eQ] using h0
      · by_contra hne
        have h0 := congrFun hv (Sum.inr x)
        have h1 : (∑ col : Fin mi → Fin 27, (if wtW w mi col ≠ a ∧ col = x then (1 : ℚ) else 0) * v col) = v x := by
          rw [Finset.sum_eq_single x]
          · simp [hne]
          · intro col _ hcol; simp [hcol]
          · intro h; exact absurd (Finset.mem_univ x) h
        have hv0 : v x = 0 := by
          change (∑ col : Fin mi → Fin 27, M (Sum.inr x) col * v col) = 0 at h0
          dsimp only [M, Matrix.of_apply] at h0
          rwa [h1] at h0
        exact hx hv0
    · intro ⟨he, hw⟩; funext row
      match row with
      | Sum.inl (j, x) =>
        have h0 := congrFun (he j) x
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, eQ] using h0
      | Sum.inr x =>
        change (∑ col : Fin mi → Fin 27, (if wtW w mi col ≠ a ∧ col = x then (1 : ℚ) else 0) * v col) = 0
        exact Finset.sum_eq_zero fun col _ => by
          by_cases h : wtW w mi col ≠ a ∧ col = x
          · rw [if_pos h, one_mul]
            by_contra hv; exact h.1 (hw col hv)
          · simp [h]
  have hkerE : LinearMap.ker (Matrix.toLin' (M.map ι)) =
      Submodule.span E {v : (Fin mi → Fin 27) → E |
        (∀ j, ((lieQ w mi j 1).map ι).mulVec v = 0) ∧ (∀ x, v x ≠ 0 → wtW w mi x = a)} := by
    have hsub : {v : (Fin mi → Fin 27) → E |
        (∀ j, ((lieQ w mi j 1).map ι).mulVec v = 0) ∧ (∀ x, v x ≠ 0 → wtW w mi x = a)} =
        (LinearMap.ker (Matrix.toLin' (M.map ι)) : Set ((Fin mi → Fin 27) → E)) := by
      ext v; constructor
      · intro ⟨he, hw⟩; funext row
        match row with
        | Sum.inl (j, x) =>
          have h0 := congrFun (he j) x
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, eQ] using h0
        | Sum.inr x =>
          change (∑ col : Fin mi → Fin 27, ι (if wtW w mi col ≠ a ∧ col = x then (1 : ℚ) else 0) * v col) = 0
          exact Finset.sum_eq_zero fun col _ => by
            by_cases h : wtW w mi col ≠ a ∧ col = x
            · rw [if_pos h, map_one, one_mul]
              by_contra hv; exact h.1 (hw col hv)
            · simp [h]
      · intro hv
        refine ⟨fun j => funext fun x => ?_, fun x hx => ?_⟩
        · have h0 := congrFun hv (Sum.inl (j, x))
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, eQ] using h0
        · by_contra hne
          have h0 := congrFun hv (Sum.inr x)
          have h1 : (∑ col : Fin mi → Fin 27, ι (if wtW w mi col ≠ a ∧ col = x then (1 : ℚ) else 0) * v col) = v x := by
            rw [Finset.sum_eq_single x]
            · simp [hne]
            · intro col _ hcol; simp [hcol]
            · intro h; exact absurd (Finset.mem_univ x) h
          have hv0 : v x = 0 := by
            change (∑ col : Fin mi → Fin 27, ι (M (Sum.inr x) col) * v col) = 0 at h0
            dsimp only [M, Matrix.of_apply] at h0
            rwa [h1] at h0
          exact hx hv0
    rw [hsub, Submodule.span_eq]
  rw [← hkerE, finrank_ker_map_eq ι M, hkerQ]

lemma trace_commutant_op {E : Type} [Field E] [CharZero E]
    (w : Fin 27 → Fin 6 → ℤ)
    (hinj : Function.Injective w)
    (homega : ∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
      ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0)
    (hrefl : ∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
      ∀ j : Fin 6, w t j = w r j - w r i * Ctn0 i j)
    (mi bi : ℕ) (spl : Bool)
    (enc : (Fin bi → E) →ₗ[E] Matrix (Fin mi → Fin 27) (Fin mi → Fin 27) E)
    (dec : Matrix (Fin mi → Fin 27) (Fin mi → Fin 27) E →ₗ[E] (Fin bi → E))
    (hleft : Function.LeftInverse dec enc)
    (hrange : ∀ X : Matrix (Fin mi → Fin 27) (Fin mi → Fin 27) E,
      X ∈ LinearMap.range enc ↔
        ∀ (j : Fin 6) (c : ℤ), (c = 1 ∨ c = -1) →
          (lieQ w mi j c).map (Rat.castHom E) * X = X * (lieQ w mi j c).map (Rat.castHom E)) :
    let A : Fin bi → Fin bi → E := fun x y =>
      let z := enc fun j => if j = y then 1 else 0
      dec (if spl then z else z.transpose) x
    (Matrix.of A).trace =
      ((∑ a ∈ (Finset.univ : Finset (Fin mi → Fin 27)).image (wtW w mi),
        (Module.finrank ℚ (hwSub w mi a)) ^ (if spl then 2 else 1 : ℕ) : ℕ) : E) := by
  classical
  intro A
  let ι : ℚ →+* E := Rat.castHom E
  let Word := Fin mi → Fin 27
  let Wts := (Finset.univ : Finset Word).image (wtW w mi)
  let multQ := fun a : Fin 6 → ℤ => Module.finrank ℚ (hwSub w mi a)
  let CommQ : Submodule ℚ (Matrix Word Word ℚ) :=
    mkSub { X | ∀ (j : Fin 6) (c : ℤ), (c = 1 ∨ c = -1) →
        lieQ w mi j c * X = X * lieQ w mi j c }
      (fun _ _ _ => by simp)
      (fun h1 h2 j c hc => by rw [mul_add, add_mul, h1 j c hc, h2 j c hc])
      (fun r X h j c hc => by rw [mul_smul_comm, smul_mul_assoc, h j c hc])
  obtain ⟨B, dQ, hB_mem, hB_li, hB_span, hdQ_pos, hB_tr⟩ :=
    commutant_basis_Q w mi hinj homega hrefl
  let Idx := Σ a : ↥Wts, Fin (multQ a.1) × Fin (multQ a.1)
  let k := Fintype.card Idx
  let eIdx : Fin k ≃ Idx := (Fintype.equivFin Idx).symm
  let Cidx := Word × Word
  let Ridx := (Fin 6 × Bool) × Word × Word
  let M_comm : Matrix Ridx Cidx ℚ := Matrix.of fun r c =>
    let L := lieQ w mi r.1.1 (if r.1.2 then 1 else -1)
    (if r.2.2 = c.2 then L r.2.1 c.1 else 0) - (if r.2.1 = c.1 then L c.2 r.2.2 else 0)
  have hsum_left : ∀ (K : Type) [Field K] (L : Matrix Word Word K)
      (X : Matrix Word Word K) (x y : Word),
      (∑ p : Word, ∑ q : Word, (if y = q then L x p else 0) * X p q) = (L * X) x y := by
    intro K _ L X x y
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro q _ hq; rw [if_neg (Ne.symm hq), zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hsum_right : ∀ (K : Type) [Field K] (L : Matrix Word Word K)
      (X : Matrix Word Word K) (x y : Word),
      (∑ p : Word, ∑ q : Word, (if x = p then L q y else 0) * X p q) = (X * L) x y := by
    intro K _ L X x y
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun q _ => by rw [if_pos rfl, mul_comm]
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ => by rw [if_neg (Ne.symm hp), zero_mul]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hcomm_entry : ∀ (K : Type) [Field K] (ιK : ℚ →+* K)
      (j : Fin 6) (pos : Bool) (X : Matrix Word Word K) (x y : Word),
      ((M_comm.map ιK).mulVec (fun p : Cidx => X p.1 p.2)) ((j, pos), x, y) =
        (((lieQ w mi j (if pos then 1 else -1)).map ιK) * X -
          X * ((lieQ w mi j (if pos then 1 else -1)).map ιK)) x y := by
    intro K _ ιK j pos X x y
    have hmap_ite : ∀ (P : Prop) [Decidable P] (r : ℚ),
        ιK (if P then r else 0) = if P then ιK r else 0 := fun P _ r => by
      by_cases h : P <;> simp [h]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hrew : ∀ p q : Word,
        (M_comm.map ιK) ((j, pos), x, y) (p, q) * X p q =
          (if y = q then ((lieQ w mi j (if pos then 1 else -1)).map ιK) x p else 0) * X p q -
          (if x = p then ((lieQ w mi j (if pos then 1 else -1)).map ιK) q y else 0) * X p q := by
      intro p q
      simp only [M_comm, Matrix.map_apply, Matrix.of_apply, map_sub, hmap_ite, sub_mul]
    simp_rw [hrew, Finset.sum_sub_distrib]
    rw [hsum_left K ((lieQ w mi j (if pos then 1 else -1)).map ιK) X x y,
        hsum_right K ((lieQ w mi j (if pos then 1 else -1)).map ιK) X x y]
    rfl
  have hker_comm_Q : ∀ X : Matrix Word Word ℚ,
      (fun p : Cidx => X p.1 p.2) ∈ LinearMap.ker (Matrix.toLin' M_comm) ↔ X ∈ CommQ := by
    have hmap_M : M_comm.map (RingHom.id ℚ) = M_comm := Matrix.ext fun _ _ => rfl
    have hmap_L : ∀ (j : Fin 6) (b : Bool),
        (lieQ w mi j (if b then 1 else -1)).map (RingHom.id ℚ) =
        lieQ w mi j (if b then 1 else -1) := fun _ _ => Matrix.ext fun _ _ => rfl
    intro X; constructor
    · intro hX j c hc
      ext x y
      have hpos : c = (if c == 1 then 1 else -1) := by rcases hc with rfl | rfl <;> rfl
      have h0 : (M_comm.mulVec (fun p : Cidx => X p.1 p.2)) ((j, c == 1), x, y) = 0 :=
        congrFun hX ((j, c == 1), x, y)
      have he := hcomm_entry ℚ (RingHom.id ℚ) j (c == 1) X x y
      rw [hmap_M, hmap_L] at he
      rw [he] at h0
      rw [hpos]
      exact sub_eq_zero.mp h0
    · intro hX; funext ⟨⟨j, pos⟩, x, y⟩
      have hc := hX j (if pos then 1 else -1) (by cases pos <;> simp)
      change (M_comm.mulVec (fun p : Cidx => X p.1 p.2)) ((j, pos), x, y) = 0
      have he := hcomm_entry ℚ (RingHom.id ℚ) j pos X x y
      rw [hmap_M, hmap_L] at he
      rw [he, Matrix.sub_apply, congrFun (congrFun hc x) y, sub_self]
  have hker_comm_E : ∀ X : Matrix Word Word E,
      (fun p : Cidx => X p.1 p.2) ∈ LinearMap.ker (Matrix.toLin' (M_comm.map ι)) ↔
        X ∈ LinearMap.range enc := by
    intro X; rw [hrange X]
    constructor
    · intro hX j c hc
      ext x y
      have hpos : c = (if c == 1 then 1 else -1) := by rcases hc with rfl | rfl <;> rfl
      have h0 : ((M_comm.map ι).mulVec (fun p : Cidx => X p.1 p.2)) ((j, c == 1), x, y) = 0 :=
        congrFun hX ((j, c == 1), x, y)
      rw [hcomm_entry E ι j (c == 1) X x y] at h0
      rw [hpos]
      exact sub_eq_zero.mp h0
    · intro hX; funext ⟨⟨j, pos⟩, x, y⟩
      have hc := hX j (if pos then 1 else -1) (by cases pos <;> simp)
      change ((M_comm.map ι).mulVec (fun p : Cidx => X p.1 p.2)) ((j, pos), x, y) = 0
      rw [hcomm_entry E ι j pos X x y, Matrix.sub_apply, congrFun (congrFun hc x) y, sub_self]
  let flatQ : Matrix Word Word ℚ →ₗ[ℚ] (Cidx → ℚ) :=
    { toFun := fun X p => X p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hflat_inj : Function.Injective flatQ := fun X Y h =>
    Matrix.ext fun x y => congrFun h (x, y)
  let vQ : Fin k → LinearMap.ker (Matrix.toLin' M_comm) := fun j =>
    ⟨flatQ (B (eIdx j)), (hker_comm_Q _).mpr (hB_mem (eIdx j))⟩
  have hvQ_li : LinearIndependent ℚ vQ :=
    ((hB_li.comp eIdx eIdx.injective).map' flatQ (LinearMap.ker_eq_bot.mpr hflat_inj)).of_comp
      (LinearMap.ker (Matrix.toLin' M_comm)).subtype
  have hvQ_sp : Submodule.span ℚ (Set.range vQ) = ⊤ := by
    ext ⟨f, hf⟩; simp only [Submodule.mem_top, iff_true]
    let X : Matrix Word Word ℚ := Matrix.of fun x y => f (x, y)
    have hComm_eq : Submodule.span ℚ (Set.range B) = CommQ := hB_span
    have hX_mem : X ∈ Submodule.span ℚ (Set.range B) := by
      rw [hComm_eq]; exact (hker_comm_Q X).mp hf
    have hX_eq : ∀ Y ∈ Submodule.span ℚ (Set.range B),
        (∀ h : flatQ Y ∈ LinearMap.ker (Matrix.toLin' M_comm),
          (⟨flatQ Y, h⟩ : LinearMap.ker (Matrix.toLin' M_comm)) ∈ Submodule.span ℚ (Set.range vQ)) := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Z hZ =>
        obtain ⟨idx, rfl⟩ := hZ
        intro _; have : (⟨flatQ (B idx), (hker_comm_Q _).mpr (hB_mem idx)⟩ :
            LinearMap.ker (Matrix.toLin' M_comm)) = vQ (eIdx.symm idx) := by
          simp [vQ]
        rw [this]; exact Submodule.subset_span ⟨eIdx.symm idx, rfl⟩
      | zero => intro _; exact zero_mem _
      | add Y₁ Y₂ h1 h2 ih1 ih2 =>
        intro _; exact add_mem (ih1 ((hker_comm_Q _).mpr (hComm_eq ▸ h1)))
          (ih2 ((hker_comm_Q _).mpr (hComm_eq ▸ h2)))
      | smul r Y₁ h1 ih1 =>
        intro _; exact Submodule.smul_mem _ r (ih1 ((hker_comm_Q _).mpr (hComm_eq ▸ h1)))
    exact hX_eq X hX_mem hf
  let bQ : Module.Basis (Fin k) ℚ (LinearMap.ker (Matrix.toLin' M_comm)) :=
    Module.Basis.mk hvQ_li (le_of_eq hvQ_sp.symm)
  obtain ⟨bE, hbE⟩ := ker_map_basis ι M_comm bQ
  let encKer : (Fin bi → E) →ₗ[E] LinearMap.ker (Matrix.toLin' (M_comm.map ι)) :=
    { toFun := fun v => ⟨fun p => enc v p.1 p.2, (hker_comm_E _).mpr ⟨v, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (funext fun p => by simp [map_add])
      map_smul' := fun c x => Subtype.ext (funext fun p => by simp [map_smul]) }
  let decKer : LinearMap.ker (Matrix.toLin' (M_comm.map ι)) →ₗ[E] (Fin bi → E) :=
    { toFun := fun X => dec (Matrix.of fun x y => X.1 (x, y))
      map_add' := fun x y => by simp [← map_add]; rfl
      map_smul' := fun c x => by simp [← map_smul]; rfl }
  let eComm : (Fin bi → E) ≃ₗ[E] LinearMap.ker (Matrix.toLin' (M_comm.map ι)) :=
    LinearEquiv.ofLinear encKer decKer
      (LinearMap.ext fun X => Subtype.ext (funext fun p => by
        obtain ⟨v, hv⟩ := (hker_comm_E (Matrix.of fun x y => X.1 (x, y))).mp X.2
        have : dec (Matrix.of fun x y => X.1 (x, y)) = v := by rw [← hv]; exact hleft v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, encKer, decKer, LinearMap.coe_mk,
          AddHom.coe_mk, this]
        exact congrFun (congrFun hv p.1) p.2))
      (LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, encKer, decKer, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact hleft v)
  let T_op : (Fin bi → E) →ₗ[E] (Fin bi → E) := (Matrix.of A).mulVecLin
  have hT_op_eq : ∀ v, T_op v = dec (if spl then enc v else (enc v).transpose) := by
    intro v
    have hv_eq : v = ∑ y : Fin bi, v y • (fun j : Fin bi => if j = y then (1 : E) else 0) := by
      funext j; simp [Finset.sum_apply]
    conv_rhs => rw [hv_eq]
    simp only [map_sum, map_smul]
    funext x
    simp only [T_op, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, A]
    cases spl <;> simp [Matrix.transpose_sum, Matrix.transpose_smul, map_sum, map_smul, mul_comm]
  let S_op : LinearMap.ker (Matrix.toLin' (M_comm.map ι)) →ₗ[E]
      LinearMap.ker (Matrix.toLin' (M_comm.map ι)) :=
    eComm.toLinearMap.comp (T_op.comp eComm.symm.toLinearMap)
  have htrace_eq : (Matrix.of A).trace = LinearMap.trace E _ S_op := by
    have h1 : (Matrix.of A).trace = LinearMap.trace E _ T_op := by
      rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin bi)) T_op]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, T_op,
        Pi.basisFun_apply, Pi.basisFun_repr, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1]
    exact (LinearMap.trace_conj' T_op eComm).symm
  have hS_app : ∀ j : Fin k,
      S_op (bE j) =
        if spl then bE j
        else ι (dQ (eIdx j).1 (eIdx j).2.1 / dQ (eIdx j).1 (eIdx j).2.2) •
          bE (eIdx.symm ⟨(eIdx j).1, ((eIdx j).2.2, (eIdx j).2.1)⟩) := by
    intro j
    apply Subtype.ext; funext p
    have hbj : (bE j).1 = fun q => ι (B (eIdx j) q.1 q.2) := by
      funext q; rw [hbE j]; simp only [bQ, Module.Basis.mk_apply, vQ, flatQ, LinearMap.coe_mk]; rfl
    have henc_inv : enc (eComm.symm (bE j)) = Matrix.of fun x y => (bE j).1 (x, y) := by
      have := congrArg Subtype.val (eComm.apply_symm_apply (bE j))
      exact Matrix.ext fun x y => congrFun this (x, y)
    change enc (T_op (eComm.symm (bE j))) p.1 p.2 = _
    rw [hT_op_eq, henc_inv]
    have hmem_ran : (if spl then Matrix.of fun x y => (bE j).1 (x, y)
        else (Matrix.of fun x y => (bE j).1 (x, y)).transpose) ∈ LinearMap.range enc := by
      cases spl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hker_comm_E]
        rcases hje : eIdx j with ⟨a, ⟨r, s⟩⟩
        have htr_entry : ∀ q : Cidx, (Matrix.of fun x y => (bE j).1 (x, y)).transpose q.1 q.2 =
            ι (dQ a r / dQ a s) * (bE (eIdx.symm ⟨a, (s, r)⟩)).1 q := fun q => by
          simp only [Matrix.transpose_apply, Matrix.of_apply, hbj, hje, hbE,
            Equiv.apply_symm_apply, bQ, vQ, flatQ, Module.Basis.mk_apply]
          have htr := congrFun (congrFun (hB_tr a r s) q.1) q.2
          simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at htr
          rw [← map_mul]; exact congrArg ι htr
        have hfun : (fun q : Cidx => (Matrix.of fun x y => (bE j).1 (x, y)).transpose q.1 q.2) =
            ι (dQ a r / dQ a s) • (bE (eIdx.symm ⟨a, (s, r)⟩)).1 := funext htr_entry
        rw [hfun]
        exact Submodule.smul_mem _ _ (bE (eIdx.symm ⟨a, (s, r)⟩)).2
      · simp only [↓reduceIte]
        obtain ⟨v, hv⟩ := (hker_comm_E (Matrix.of fun x y => (bE j).1 (x, y))).mp (bE j).2
        exact ⟨v, hv⟩
    obtain ⟨v0, hv0⟩ := hmem_ran
    have hdec_eq : dec (if spl then Matrix.of fun x y => (bE j).1 (x, y)
        else (Matrix.of fun x y => (bE j).1 (x, y)).transpose) = v0 := by
      rw [← hv0]; exact hleft v0
    rw [hdec_eq, hv0]
    cases spl
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply, Matrix.of_apply, hbj,
        Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hbE, bQ, vQ, flatQ,
        Module.Basis.mk_apply, Equiv.apply_symm_apply]
      rcases hje : eIdx j with ⟨a, ⟨r, s⟩⟩
      have htr := congrFun (congrFun (hB_tr a r s) p.1) p.2
      simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at htr
      have htrE := congrArg ι htr
      rw [map_mul] at htrE
      exact htrE
    · simp only [↓reduceIte, Matrix.of_apply, hbj]
  rw [htrace_eq, LinearMap.trace_eq_matrix_trace E bE S_op, Matrix.trace]
  have hdiag : ∀ j : Fin k, LinearMap.toMatrix bE bE S_op j j =
      if spl then (1 : E)
      else if (eIdx j).2.1 = (eIdx j).2.2 then (1 : E) else 0 := by
    intro j
    rw [LinearMap.toMatrix_apply, hS_app j]
    cases spl
    · simp only [Bool.false_eq_true, ↓reduceIte, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hrs : (eIdx j).2.1 = (eIdx j).2.2
      · rw [if_pos hrs]
        have hidx_eq : eIdx.symm ⟨(eIdx j).1, ((eIdx j).2.2, (eIdx j).2.1)⟩ = j := by
          apply eIdx.injective; simp only [Equiv.apply_symm_apply]
          rcases hje : eIdx j with ⟨a, ⟨r, s⟩⟩
          rw [hje] at hrs; dsimp at hrs ⊢; subst hrs; rfl
        rw [hidx_eq, if_pos rfl, mul_one, hrs, div_self (ne_of_gt (hdQ_pos _ _)), map_one]
      · rw [if_neg hrs]
        have hidx_ne : eIdx.symm ⟨(eIdx j).1, ((eIdx j).2.2, (eIdx j).2.1)⟩ ≠ j := by
          intro h; have h1 := congrArg eIdx h; simp only [Equiv.apply_symm_apply] at h1
          rcases hje : eIdx j with ⟨a, ⟨r, s⟩⟩
          rw [hje] at hrs h1; dsimp at hrs h1
          have h2 : (s, r) = (r, s) := eq_of_heq (Sigma.ext_iff.mp h1).2
          exact hrs (Prod.mk.inj h2).1.symm
        rw [if_neg hidx_ne, mul_zero]
    · simp only [↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply, if_pos rfl]
  simp only [Matrix.diag, hdiag]
  rw [Equiv.sum_comp eIdx (fun idx : Idx =>
    if spl then (1 : E) else if idx.2.1 = idx.2.2 then (1 : E) else 0)]
  dsimp only [Idx]
  rw [Fintype.sum_sigma]
  rw [Nat.cast_sum, ← Finset.sum_coe_sort Wts]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases spl
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_one]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq, multQ]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq, multQ]

end RepTheory

end MinusculeConicHelpers
