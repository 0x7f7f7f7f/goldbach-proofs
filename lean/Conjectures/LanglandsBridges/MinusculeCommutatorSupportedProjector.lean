import Mathlib

namespace MinusculeProjectorProof

private lemma mul_diag_entry {E I : Type} [Field E] [Fintype I] [DecidableEq I]
    (a : I → E) (v : Matrix I I E) (j k : I) :
    (Matrix.diagonal a * v - v * Matrix.diagonal a) j k = (a j - a k) * v j k := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma end_one_sub_mul {E M : Type} [Field E] [AddCommGroup M] [Module E M]
    (δ₁ δ₂ : Module.End E M) :
    1 - (1 - δ₁) * (1 - δ₂) = δ₁ + δ₂ - δ₁ * δ₂ := by
  noncomm_ring

private lemma end_one_sub_mul_raw {E M : Type} [Field E] [AddCommGroup M] [Module E M]
    (A B : Module.End E M) :
    1 - A * B = (1 - A) + (1 - B) - (1 - A) * (1 - B) := by
  noncomm_ring

private lemma core_proof
    (E A B C H : Type) [Field E] [CharZero E]
    [Ring A] [Ring B] [Ring C] [Algebra E A] [Algebra E B] [Algebra E C]
    [AddCommGroup H] [Module E H]
    (D : Submodule E (Matrix (Fin 27) (Fin 27) E))
    (d : Fin 27 → E)
    (x y : Fin 6 → Matrix (Fin 27) (Fin 27) E)
    (s : Fin 6 → Equiv.Perm (Fin 27))
    (ad : Matrix (Fin 27) (Fin 27) E → Module.End E (Matrix (Fin 27) (Fin 27) E))
    (P : Module.End E (Matrix (Fin 27) (Fin 27) E))
    (res : A →ₐ[E] C) (push : A →ₐ[E] B)
    (tensor : Module.End E (Matrix (Fin 27) (Fin 27) E) →ₐ[E] B)
    (supp : H →ₗ[E] A)
    (hd_inj : Function.Injective d)
    (hd_mem : Matrix.diagonal d ∈ D)
    (hxy : ∀ i, x i ∈ D ∧ y i ∈ D ∧ x i * x i = 0 ∧ y i * y i = 0)
    (hw : ∀ i (a : Fin 27 → E),
      let w := (1 + x i) * (1 - y i) * (1 + x i)
      w * Matrix.diagonal a = Matrix.diagonal (a ∘ (s i).symm) * w)
    (htrans : ∀ j k : Fin 27, ∃ l : List (Fin 6), (l.map s).prod j = k)
    (had : ∀ u v, ad u v = u * v - v * u)
    (hP : ∀ v, P v = v - (Matrix.trace v / 27) • (1 : Matrix (Fin 27) (Fin 27) E))
    (hsupp : LinearMap.range supp = LinearMap.ker res.toLinearMap)
    (hlift_ad : ∀ u ∈ D, ∃ a : A, res a = 0 ∧ push a = tensor (ad u)) :
    P.comp P = P ∧
    (∀ v, (P v = v ↔ Matrix.trace v = 0)) ∧
    ∃ h : H, res (supp h) = 0 ∧ push (supp h) = tensor P ∧
      ∀ (Z Y : Type) [AddCommGroup Z] [Module E Z] [Module B Z]
        [AddCommGroup Y] [Module E Y]
        (lift : H →ₗ[E] Z →ₗ[E] Y) (forget : Y →ₗ[E] Z),
        (∀ b z, forget (lift b z) = push (supp b) • z) →
        ∀ z : Z, (tensor P • z = z → forget (lift h z) = z) := by
  classical
  have h27_ne : (27 : E) ≠ 0 := by norm_num
  have htr_one : Matrix.trace (1 : Matrix (Fin 27) (Fin 27) E) = (27 : E) := by
    simp [Matrix.trace, Matrix.diag]
  have htr_P : ∀ v : Matrix (Fin 27) (Fin 27) E, Matrix.trace (P v) = 0 := by
    intro v
    rw [hP v, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_one,
      div_mul_cancel₀ _ h27_ne, sub_self]
  -- 1. P.comp P = P
  have hPP : P.comp P = P := by
    ext v j k
    change (P (P v)) j k = (P v) j k
    rw [hP (P v), htr_P v, zero_div, zero_smul, sub_zero]
  -- 2. Fixed space of P is traceless matrices
  have hfix : ∀ v : Matrix (Fin 27) (Fin 27) E, P v = v ↔ Matrix.trace v = 0 := by
    intro v
    constructor
    · intro hv
      have := congrArg Matrix.trace hv
      rw [htr_P v] at this
      exact this.symm
    · intro htr
      rw [hP v, htr, zero_div, zero_smul, sub_zero]
  -- Liftable non-unital subalgebra of Module.End E (Matrix (Fin 27) (Fin 27) E)
  let Liftable : Module.End E (Matrix (Fin 27) (Fin 27) E) → Prop := fun T =>
    ∃ a : A, res a = 0 ∧ push a = tensor T
  have hL_zero : Liftable 0 := ⟨0, map_zero res, by rw [map_zero, map_zero]⟩
  have hL_add : ∀ {T₁ T₂}, Liftable T₁ → Liftable T₂ → Liftable (T₁ + T₂) := by
    rintro T₁ T₂ ⟨a₁, hr₁, hp₁⟩ ⟨a₂, hr₂, hp₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, hr₁, hr₂, add_zero], by rw [map_add, map_add, hp₁, hp₂]⟩
  have hL_neg : ∀ {T}, Liftable T → Liftable (-T) := by
    rintro T ⟨a, hr, hp⟩
    exact ⟨-a, by rw [map_neg, hr, neg_zero], by rw [map_neg, map_neg, hp]⟩
  have hL_sub : ∀ {T₁ T₂}, Liftable T₁ → Liftable T₂ → Liftable (T₁ - T₂) := by
    intro T₁ T₂ h₁ h₂
    rw [sub_eq_add_neg]
    exact hL_add h₁ (hL_neg h₂)
  have hL_smul : ∀ (c : E) {T}, Liftable T → Liftable (c • T) := by
    rintro c T ⟨a, hr, hp⟩
    exact ⟨c • a, by rw [map_smul, hr, smul_zero], by rw [map_smul, map_smul, hp]⟩
  have hL_mul : ∀ {T₁ T₂}, Liftable T₁ → Liftable T₂ → Liftable (T₁ * T₂) := by
    rintro T₁ T₂ ⟨a₁, hr₁, hp₁⟩ ⟨a₂, hr₂, hp₂⟩
    exact ⟨a₁ * a₂, by rw [map_mul, hr₁, zero_mul], by rw [map_mul, map_mul, hp₁, hp₂]⟩
  have hL_sum : ∀ {α : Type} (S : Finset α) (f : α → Module.End E (Matrix (Fin 27) (Fin 27) E)),
      (∀ a ∈ S, Liftable (f a)) → Liftable (∑ a ∈ S, f a) := by
    intro α S f hf
    induction S using Finset.induction_on with
    | empty => simpa using hL_zero
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact hL_add (hf a (Finset.mem_insert_self a S))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  -- 3. Off-diagonal projector Q_off is Liftable
  let L : Module.End E (Matrix (Fin 27) (Fin 27) E) := ad (Matrix.diagonal d)
  have hL_L : Liftable L := hlift_ad (Matrix.diagonal d) hd_mem
  have hL_entry : ∀ (v : Matrix (Fin 27) (Fin 27) E) (j k : Fin 27),
      (L v) j k = (d j - d k) * v j k := by
    intro v j k
    change (ad (Matrix.diagonal d) v) j k = (d j - d k) * v j k
    rw [had]
    exact mul_diag_entry d v j k
  let factor : Fin 27 × Fin 27 → Module.End E (Matrix (Fin 27) (Fin 27) E) :=
    fun p => 1 - (d p.1 - d p.2)⁻¹ • L
  have hfac_entry : ∀ (p : Fin 27 × Fin 27) (v : Matrix (Fin 27) (Fin 27) E) (j k : Fin 27),
      (factor p v) j k = (1 - (d p.1 - d p.2)⁻¹ * (d j - d k)) * v j k := by
    intro p v j k
    change (v - (d p.1 - d p.2)⁻¹ • L v) j k = _
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hL_entry]
    ring
  let foldFac : List (Fin 27 × Fin 27) → Module.End E (Matrix (Fin 27) (Fin 27) E) :=
    fun ps => ps.foldr (fun p acc => factor p * acc) 1
  have hfold_lift : ∀ ps : List (Fin 27 × Fin 27), Liftable (1 - foldFac ps) := by
    intro ps
    induction ps with
    | nil =>
      change Liftable (1 - (1 : Module.End E (Matrix (Fin 27) (Fin 27) E)))
      rw [sub_self]
      exact hL_zero
    | cons p ps ih =>
      change Liftable (1 - factor p * foldFac ps)
      have hrewrite :
          1 - factor p * foldFac ps =
            (1 - factor p) + (1 - foldFac ps) - (1 - factor p) * (1 - foldFac ps) :=
        end_one_sub_mul_raw (factor p) (foldFac ps)
      rw [hrewrite]
      have h1f : 1 - factor p = (d p.1 - d p.2)⁻¹ • L := by
        change 1 - (1 - (d p.1 - d p.2)⁻¹ • L) = _
        abel
      have hL_1f : Liftable (1 - factor p) := by
        rw [h1f]; exact hL_smul _ hL_L
      exact hL_sub (hL_add hL_1f ih) (hL_mul hL_1f ih)
  have hfold_entry : ∀ (ps : List (Fin 27 × Fin 27)) (v : Matrix (Fin 27) (Fin 27) E) (j k : Fin 27),
      (foldFac ps v) j k =
        (ps.map (fun p => 1 - (d p.1 - d p.2)⁻¹ * (d j - d k))).prod * v j k := by
    intro ps v j k
    induction ps with
    | nil =>
      simp [foldFac]
    | cons p ps ih =>
      change (factor p (foldFac ps v)) j k = _
      rw [hfac_entry, ih]
      simp [List.map_cons, List.prod_cons, mul_assoc]
  let S_off : Finset (Fin 27 × Fin 27) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let Q_off : Module.End E (Matrix (Fin 27) (Fin 27) E) := 1 - foldFac S_off.toList
  have hL_Qoff : Liftable Q_off := hfold_lift S_off.toList
  have hQoff_diag : ∀ (v : Matrix (Fin 27) (Fin 27) E) (j : Fin 27), (Q_off v) j j = 0 := by
    intro v j
    change (v - foldFac S_off.toList v) j j = 0
    rw [Matrix.sub_apply, hfold_entry]
    have hprod : (S_off.toList.map (fun p => 1 - (d p.1 - d p.2)⁻¹ * (d j - d j))).prod = 1 := by
      apply List.prod_eq_one
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
      simp
    rw [hprod, one_mul, sub_self]
  have hQoff_off : ∀ (v : Matrix (Fin 27) (Fin 27) E) (j k : Fin 27), j ≠ k → (Q_off v) j k = v j k := by
    intro v j k hne
    change (v - foldFac S_off.toList v) j k = v j k
    rw [Matrix.sub_apply, hfold_entry]
    have hmem : (j, k) ∈ S_off.toList := by
      rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hzero_mem : (0 : E) ∈ S_off.toList.map (fun p => 1 - (d p.1 - d p.2)⁻¹ * (d j - d k)) := by
      refine List.mem_map.mpr ⟨(j, k), hmem, ?_⟩
      have hdiff : d j - d k ≠ 0 := sub_ne_zero.mpr (hd_inj.ne hne)
      rw [inv_mul_cancel₀ hdiff, sub_self]
    rw [List.prod_eq_zero hzero_mem, zero_mul, sub_zero]
  have h1Qoff_eq : ∀ v : Matrix (Fin 27) (Fin 27) E,
      ((1 - Q_off) v) = Matrix.diagonal (Matrix.diag v) := by
    intro v
    ext j k
    change (v - Q_off v) j k = Matrix.diagonal (Matrix.diag v) j k
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.sub_apply, hQoff_diag, sub_zero, Matrix.diagonal_apply_eq, Matrix.diag]
    · rw [Matrix.sub_apply, hQoff_off v j k hjk, sub_self, Matrix.diagonal_apply_ne _ hjk]
  -- 4. Nilpotent conjugation as polynomial in ad n
  let conjNilp : Matrix (Fin 27) (Fin 27) E → Module.End E (Matrix (Fin 27) (Fin 27) E) :=
    fun n => 1 + ad n + (2⁻¹ : E) • (ad n * ad n)
  have hconjNilp_apply : ∀ {n : Matrix (Fin 27) (Fin 27) E}, n * n = 0 →
      ∀ v : Matrix (Fin 27) (Fin 27) E, conjNilp n v = (1 + n) * v * (1 - n) := by
    intro n hn v
    have h1 : ad n v = n * v - v * n := had n v
    have h2 : (ad n * ad n) v = -(2 : E) • (n * v * n) := by
      change ad n (ad n v) = -(2 : E) • (n * v * n)
      rw [h1, had]
      have hl : n * (n * v - v * n) = -(n * v * n) := by
        rw [mul_sub, ← mul_assoc, hn, zero_mul, zero_sub, mul_assoc]
      have hr : (n * v - v * n) * n = n * v * n := by
        rw [sub_mul, mul_assoc v n n, hn, mul_zero, sub_zero]
      rw [hl, hr]
      ext j k
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h2ne : (2 : E) ≠ 0 := by norm_num
    change v + ad n v + (2⁻¹ : E) • (ad n * ad n) v = (1 + n) * v * (1 - n)
    rw [h1, h2, smul_smul, mul_neg, inv_mul_cancel₀ h2ne, neg_one_smul]
    noncomm_ring
  have hconjNilp_lift : ∀ {n : Matrix (Fin 27) (Fin 27) E}, n ∈ D → Liftable (1 - conjNilp n) := by
    intro n hnD
    have hrew : 1 - conjNilp n = -(ad n + (2⁻¹ : E) • (ad n * ad n)) := by
      change 1 - (1 + ad n + (2⁻¹ : E) • (ad n * ad n)) = _
      abel
    rw [hrew]
    have hLn : Liftable (ad n) := hlift_ad n hnD
    exact hL_neg (hL_add hLn (hL_smul _ (hL_mul hLn hLn)))
  -- Simple reflection conjugation operators C_op i
  let C_op : Fin 6 → Module.End E (Matrix (Fin 27) (Fin 27) E) := fun i =>
    conjNilp (x i) * conjNilp (-y i) * conjNilp (x i)
  have hC_lift : ∀ i : Fin 6, Liftable (1 - C_op i) := by
    intro i
    have hxD : x i ∈ D := (hxy i).1
    have hnyD : -y i ∈ D := D.neg_mem (hxy i).2.1
    have hL1 := hconjNilp_lift hxD
    have hL2 := hconjNilp_lift hnyD
    have hmul : ∀ {T₁ T₂ : Module.End E (Matrix (Fin 27) (Fin 27) E)},
        Liftable (1 - T₁) → Liftable (1 - T₂) → Liftable (1 - T₁ * T₂) := by
      intro T₁ T₂ h1 h2
      have hrew := end_one_sub_mul (1 - T₁) (1 - T₂)
      have heq : 1 - (1 - (1 - T₁)) * (1 - (1 - T₂)) = 1 - T₁ * T₂ := by
        simp
      rw [heq] at hrew
      rw [hrew]
      exact hL_sub (hL_add h1 h2) (hL_mul h1 h2)
    exact hmul (hmul hL1 hL2) hL1
  have hC_diag : ∀ (i : Fin 6) (a : Fin 27 → E),
      C_op i (Matrix.diagonal a) = Matrix.diagonal (a ∘ (s i).symm) := by
    intro i a
    have hxx : x i * x i = 0 := (hxy i).2.2.1
    have hyy : y i * y i = 0 := (hxy i).2.2.2
    have hnyy : (-y i) * (-y i) = 0 := by simpa using hyy
    let w : Matrix (Fin 27) (Fin 27) E := (1 + x i) * (1 - y i) * (1 + x i)
    let winv : Matrix (Fin 27) (Fin 27) E := (1 - x i) * (1 + y i) * (1 - x i)
    have hx_inv : (1 + x i) * (1 - x i) = 1 := by
      calc (1 + x i) * (1 - x i) = 1 - x i * x i := by noncomm_ring
        _ = 1 := by rw [hxx, sub_zero]
    have hy_inv : (1 - y i) * (1 + y i) = 1 := by
      calc (1 - y i) * (1 + y i) = 1 - y i * y i := by noncomm_ring
        _ = 1 := by rw [hyy, sub_zero]
    have hww : w * winv = 1 := by
      dsimp only [w, winv]
      calc (1 + x i) * (1 - y i) * (1 + x i) * ((1 - x i) * (1 + y i) * (1 - x i))
          = (1 + x i) * (1 - y i) * ((1 + x i) * (1 - x i)) * (1 + y i) * (1 - x i) := by
            simp only [mul_assoc]
        _ = (1 + x i) * ((1 - y i) * (1 + y i)) * (1 - x i) := by
            rw [hx_inv, mul_one]; simp only [mul_assoc]
        _ = (1 + x i) * (1 - x i) := by rw [hy_inv, mul_one]
        _ = 1 := hx_inv
    have hCw : C_op i (Matrix.diagonal a) = w * Matrix.diagonal a * winv := by
      change conjNilp (x i) (conjNilp (-y i) (conjNilp (x i) (Matrix.diagonal a))) = _
      rw [hconjNilp_apply hxx, hconjNilp_apply hnyy, hconjNilp_apply hxx]
      simp only [w, winv, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc]
    rw [hCw, hw i a, mul_assoc, hww, mul_one]
  -- List products of C_op
  let C_list : List (Fin 6) → Module.End E (Matrix (Fin 27) (Fin 27) E) :=
    fun l => l.foldr (fun i acc => C_op i * acc) 1
  have hClist_lift : ∀ l : List (Fin 6), Liftable (1 - C_list l) := by
    intro l
    induction l with
    | nil =>
      change Liftable (1 - (1 : Module.End E (Matrix (Fin 27) (Fin 27) E)))
      rw [sub_self]; exact hL_zero
    | cons i l ih =>
      change Liftable (1 - C_op i * C_list l)
      have heq :
          1 - C_op i * C_list l =
            (1 - C_op i) + (1 - C_list l) - (1 - C_op i) * (1 - C_list l) :=
        end_one_sub_mul_raw (C_op i) (C_list l)
      rw [heq]
      exact hL_sub (hL_add (hC_lift i) ih) (hL_mul (hC_lift i) ih)
  have hClist_diag : ∀ (l : List (Fin 6)) (a : Fin 27 → E),
      C_list l (Matrix.diagonal a) = Matrix.diagonal (a ∘ ((l.map s).prod).symm) := by
    intro l a
    induction l with
    | nil =>
      change Matrix.diagonal a = Matrix.diagonal (a ∘ (1 : Equiv.Perm (Fin 27)).symm)
      rfl
    | cons i l ih =>
      change C_op i (C_list l (Matrix.diagonal a)) = _
      rw [ih, hC_diag]
      rfl
  -- Finite subgroup G generated by s
  let G : Subgroup (Equiv.Perm (Fin 27)) := Subgroup.closure (Set.range s)
  have hG_mem_rep : ∀ σ ∈ G, ∃ l : List (Fin 6), (l.map s).prod = σ := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨i, rfl⟩
      exact ⟨[i], by simp⟩
    | one =>
      exact ⟨[], by simp⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨l₁, hl₁⟩
      rcases ih₂ with ⟨l₂, hl₂⟩
      exact ⟨l₁ ++ l₂, by simp [List.map_append, List.prod_append, hl₁, hl₂]⟩
    | inv g _ ih =>
      rcases ih with ⟨l, hl⟩
      have hord_pos : 0 < orderOf g := orderOf_pos g
      have hinv_eq : g ^ (orderOf g - 1) = g⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
      have hpow : ∀ n : ℕ, ∃ ln : List (Fin 6), (ln.map s).prod = g ^ n := by
        intro n
        induction n with
        | zero => exact ⟨[], by simp⟩
        | succ n ihn =>
          rcases ihn with ⟨ln, hln⟩
          exact ⟨l ++ ln, by simp [List.map_append, List.prod_append, hl, hln, pow_succ']⟩
      obtain ⟨ln, hln⟩ := hpow (orderOf g - 1)
      exact ⟨ln, hln.trans hinv_eq⟩
  have hG_rep : ∀ σ : G, ∃ l : List (Fin 6), (l.map s).prod = σ.val :=
    fun σ => hG_mem_rep σ.val σ.property
  have hG_trans : ∀ j k : Fin 27, ∃ τ : G, τ.val j = k := by
    intro j k
    obtain ⟨l, hl⟩ := htrans j k
    have hmem : (l.map s).prod ∈ G := by
      clear hl
      induction l with
      | nil => exact G.one_mem
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons]
        exact G.mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) ih
    exact ⟨⟨(l.map s).prod, hmem⟩, hl⟩
  -- Choose a representative list for each σ : G
  let rep : G → List (Fin 6) := fun σ => Classical.choose (hG_rep σ)
  have hrep : ∀ σ : G, ((rep σ).map s).prod = σ.val :=
    fun σ => Classical.choose_spec (hG_rep σ)
  -- Diagonal averaging operator P_diag
  let P_diag : Module.End E (Matrix (Fin 27) (Fin 27) E) :=
    (Fintype.card G : E)⁻¹ • ∑ σ : G, (1 - C_list (rep σ)) * (1 - Q_off)
  have hL_Pdiag : Liftable P_diag := by
    refine hL_smul _ (hL_sum Finset.univ _ fun σ _ => ?_)
    have hrew : (1 - C_list (rep σ)) * (1 - Q_off) =
        (1 - C_list (rep σ)) - (1 - C_list (rep σ)) * Q_off := by
      rw [mul_sub, mul_one]
    rw [hrew]
    exact hL_sub (hClist_lift (rep σ)) (hL_mul (hClist_lift (rep σ)) hL_Qoff)
  have hPdiag_term : ∀ (σ : G) (v : Matrix (Fin 27) (Fin 27) E),
      ((1 - C_list (rep σ)) * (1 - Q_off)) v =
        Matrix.diagonal (fun j => v j j - v (σ.val.symm j) (σ.val.symm j)) := by
    intro σ v
    change ((1 - Q_off) v) - C_list (rep σ) ((1 - Q_off) v) = _
    rw [h1Qoff_eq v, hClist_diag, hrep σ]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_eq]
      rfl
    · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hjk, Matrix.diagonal_apply_ne _ hjk,
        Matrix.diagonal_apply_ne _ hjk, sub_self]
  have hfiber_card : ∀ (j k : Fin 27),
      (Finset.univ.filter (fun σ : G => σ.val.symm j = k)).card =
        (Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card := by
    intro j k
    obtain ⟨τ, hτ⟩ := hG_trans k j
    refine Finset.card_bij (fun σ _ => σ * τ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      have hσj : σ.val.symm j = k := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (σ.val * τ.val⁻¹).symm j = j
      rw [Equiv.symm_apply_eq]
      change j = σ.val (τ.val⁻¹ j)
      have hτinv : τ.val⁻¹ j = k := (Equiv.symm_apply_eq τ.val).mpr hτ.symm
      rw [hτinv, ← hσj, Equiv.apply_symm_apply]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      have hσj : σ.val.symm j = j := (Finset.mem_filter.mp hσ).2
      have hmem : σ * τ ∈ Finset.univ.filter (fun σ : G => σ.val.symm j = k) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (σ.val * τ.val).symm j = k
        rw [Equiv.symm_apply_eq]
        change j = σ.val (τ.val k)
        rw [hτ]
        exact (Equiv.symm_apply_eq σ.val).mp hσj
      exact ⟨σ * τ, hmem, mul_inv_cancel_right σ τ⟩
  have hPdiag_off : ∀ (v : Matrix (Fin 27) (Fin 27) E) (j k : Fin 27),
      j ≠ k → (P_diag v) j k = 0 := by
    intro v j k hne
    dsimp only [P_diag]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply]
    have hsum0 : ∑ σ : G, (((1 - C_list (rep σ)) * (1 - Q_off)) v) j k = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [hPdiag_term, Matrix.diagonal_apply_ne _ hne]
    rw [hsum0, smul_zero]
  have hPdiag_diag : ∀ (v : Matrix (Fin 27) (Fin 27) E) (j : Fin 27),
      (P_diag v) j j = v j j - Matrix.trace v / 27 := by
    intro v j
    dsimp only [P_diag]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hsum_eq :
        ∑ σ : G, (((1 - C_list (rep σ)) * (1 - Q_off)) v) j j =
          (Fintype.card G : E) * v j j - ∑ σ : G, v (σ.val.symm j) (σ.val.symm j) := by
      calc ∑ σ : G, (((1 - C_list (rep σ)) * (1 - Q_off)) v) j j
          = ∑ σ : G, (v j j - v (σ.val.symm j) (σ.val.symm j)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hPdiag_term, Matrix.diagonal_apply_eq]
        _ = (∑ _σ : G, v j j) - ∑ σ : G, v (σ.val.symm j) (σ.val.symm j) :=
            Finset.sum_sub_distrib _ _
        _ = (Fintype.card G : E) * v j j - ∑ σ : G, v (σ.val.symm j) (σ.val.symm j) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_eq]
    have hcardG_ne : (Fintype.card G : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    have hsum_avg :
        ∑ σ : G, v (σ.val.symm j) (σ.val.symm j) =
          ((Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card : E) * Matrix.trace v := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (Fin 27)))
        (g := fun σ : G => σ.val.symm j) (f := fun σ : G => v (σ.val.symm j) (σ.val.symm j))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      have hinner : ∀ k : Fin 27,
          ∑ σ ∈ Finset.univ.filter (fun σ : G => σ.val.symm j = k),
            v (σ.val.symm j) (σ.val.symm j) =
            ((Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card : E) * v k k := by
        intro k
        calc ∑ σ ∈ Finset.univ.filter (fun σ : G => σ.val.symm j = k),
              v (σ.val.symm j) (σ.val.symm j)
            = ∑ _σ ∈ Finset.univ.filter (fun σ : G => σ.val.symm j = k), v k k := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              rw [(Finset.mem_filter.mp hσ).2]
          _ = ((Finset.univ.filter (fun σ : G => σ.val.symm j = k)).card : E) * v k k := by
              simp [nsmul_eq_mul]
          _ = ((Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card : E) * v k k := by
              rw [hfiber_card j k]
      simp_rw [hinner, ← Finset.mul_sum]
      rfl
    have hc0_card :
        Fintype.card G = 27 * (Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (Fin 27)))
        (f := fun σ : G => σ.val.symm j) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ] at h
      rw [h]
      simp_rw [hfiber_card j]
      simp
    have hc0_pos : 0 < (Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card := by
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hc0_ne : ((Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card : E) ≠ 0 :=
      Nat.cast_ne_zero.mpr hc0_pos.ne'
    have hcardG_eq :
        (Fintype.card G : E) =
          (27 : E) * ((Finset.univ.filter (fun σ : G => σ.val.symm j = j)).card : E) := by
      exact_mod_cast hc0_card
    rw [hsum_avg, mul_sub, inv_mul_cancel_left₀ hcardG_ne, hcardG_eq]
    field_simp [h27_ne, hc0_ne]
  -- Assemble P = Q_off + P_diag
  have hP_eq : P = Q_off + P_diag := by
    ext v j k
    change (P v) j k = (Q_off v) j k + (P_diag v) j k
    by_cases hjk : j = k
    · subst hjk
      rw [hQoff_diag, zero_add, hPdiag_diag, hP v, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_eq, mul_one]
    · rw [hQoff_off v j k hjk, hPdiag_off v j k hjk, add_zero, hP v, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hjk, mul_zero, sub_zero]
  have hL_P : Liftable P := by
    rw [hP_eq]
    exact hL_add hL_Qoff hL_Pdiag
  obtain ⟨a, ha_res, ha_push⟩ := hL_P
  have ha_mem : a ∈ LinearMap.range supp := by
    rw [hsupp]
    exact ha_res
  obtain ⟨h, hh⟩ := ha_mem
  refine ⟨hPP, hfix, h, ?_, ?_, ?_⟩
  · rw [hh, ha_res]
  · rw [hh, ha_push]
  · intro Z Y _ _ _ _ _ lift forget hforget z hz
    rw [hforget h z, hh, ha_push, hz]

private lemma main_proof : (by
  classical
  exact
    ∀ (E A B C H : Type) [Field E] [CharZero E]
      [Ring A] [Ring B] [Ring C] [Algebra E A] [Algebra E B] [Algebra E C]
      [AddCommGroup H] [Module E H],
      let I := Fin 27
      let M := Matrix I I E
      let J := Fin 6
      ∀ (D : Submodule E M) (d : I → E) (x y : J → M)
        (s : J → Equiv.Perm I) (ad : M → Module.End E M) (P : Module.End E M)
        (res : A →ₐ[E] C) (push : A →ₐ[E] B)
        (tensor : Module.End E M →ₐ[E] B) (supp : H →ₗ[E] A),
        Function.Injective d → Matrix.diagonal d ∈ D →
        (∀ i, x i ∈ D ∧ y i ∈ D ∧ x i * x i = 0 ∧ y i * y i = 0) →
        (∀ i (a : I → E),
          let w := (1 + x i) * (1 - y i) * (1 + x i)
          w * Matrix.diagonal a = Matrix.diagonal (a ∘ (s i).symm) * w) →
        (∀ j k : I, ∃ l : List J, (l.map s).prod j = k) →
        (∀ u v, ad u v = u*v - v*u) →
        (∀ v, P v = v - (Matrix.trace v / 27) • (1 : M)) →
        LinearMap.range supp = LinearMap.ker res.toLinearMap →
        (∀ u ∈ D, ∃ a : A, res a = 0 ∧ push a = tensor (ad u)) →
        P.comp P = P ∧
        (∀ v, (P v = v ↔ Matrix.trace v = 0)) ∧
        ∃ h : H, res (supp h) = 0 ∧ push (supp h) = tensor P ∧
          ∀ (Z Y : Type) [AddCommGroup Z] [Module E Z] [Module B Z]
            [AddCommGroup Y] [Module E Y]
            (lift : H →ₗ[E] Z →ₗ[E] Y) (forget : Y →ₗ[E] Z),
            (∀ b z, forget (lift b z) = push (supp b) • z) →
            ∀ z : Z, (tensor P • z = z → forget (lift h z) = z)) := by
  classical
  intro E A B C H _ _ _ _ _ _ _ _ _ _ _ _ _ D d x y s ad P res push tensor supp
    hd_inj hd_mem hxy hw htrans had hP hsupp hlift_ad
  exact core_proof E A B C H D d x y s ad P res push tensor supp
    hd_inj hd_mem hxy hw htrans had hP hsupp hlift_ad

end MinusculeProjectorProof

theorem Conjectures.LanglandsBridges.MinusculeCommutatorSupportedProjector : (by
  classical
  exact
    ∀ (E A B C H : Type) [Field E] [CharZero E]
      [Ring A] [Ring B] [Ring C] [Algebra E A] [Algebra E B] [Algebra E C]
      [AddCommGroup H] [Module E H],
      let I := Fin 27
      let M := Matrix I I E
      let J := Fin 6
      ∀ (D : Submodule E M) (d : I → E) (x y : J → M)
        (s : J → Equiv.Perm I) (ad : M → Module.End E M) (P : Module.End E M)
        (res : A →ₐ[E] C) (push : A →ₐ[E] B)
        (tensor : Module.End E M →ₐ[E] B) (supp : H →ₗ[E] A),
        Function.Injective d → Matrix.diagonal d ∈ D →
        (∀ i, x i ∈ D ∧ y i ∈ D ∧ x i * x i = 0 ∧ y i * y i = 0) →
        (∀ i (a : I → E),
          let w := (1 + x i) * (1 - y i) * (1 + x i)
          w * Matrix.diagonal a = Matrix.diagonal (a ∘ (s i).symm) * w) →
        (∀ j k : I, ∃ l : List J, (l.map s).prod j = k) →
        (∀ u v, ad u v = u*v - v*u) →
        (∀ v, P v = v - (Matrix.trace v / 27) • (1 : M)) →
        LinearMap.range supp = LinearMap.ker res.toLinearMap →
        (∀ u ∈ D, ∃ a : A, res a = 0 ∧ push a = tensor (ad u)) →
        P.comp P = P ∧
        (∀ v, (P v = v ↔ Matrix.trace v = 0)) ∧
        ∃ h : H, res (supp h) = 0 ∧ push (supp h) = tensor P ∧
          ∀ (Z Y : Type) [AddCommGroup Z] [Module E Z] [Module B Z]
            [AddCommGroup Y] [Module E Y]
            (lift : H →ₗ[E] Z →ₗ[E] Y) (forget : Y →ₗ[E] Z),
            (∀ b z, forget (lift b z) = push (supp b) • z) →
            ∀ z : Z, (tensor P • z = z → forget (lift h z) = z)) := MinusculeProjectorProof.main_proof
