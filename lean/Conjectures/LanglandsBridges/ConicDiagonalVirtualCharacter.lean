import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

private theorem cv_trace {E X Y Z : Type} [Field E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y]
    [AddCommGroup Z] [Module E Z] [FiniteDimensional E Z]
    (A : Module.End E X) (B : Module.End E Y) (C : Module.End E Z)
    (u : X →ₗ[E] Y) (v : Y →ₗ[E] Z) (hu : Function.Injective u)
    (hv : Function.Surjective v) (he : LinearMap.range u = LinearMap.ker v)
    (hA : ∀ x, u (A x) = B (u x)) (hC : ∀ y, v (B y) = C (v y)) :
    LinearMap.trace E Y B = LinearMap.trace E X A + LinearMap.trace E Z C := by
  obtain ⟨r, hr⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  obtain ⟨s, hs⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hv)
  have hru (x : X) : r (u x) = x := DFunLike.congr_fun hr x
  have hvs (z : Z) : v (s z) = z := DFunLike.congr_fun hs z
  have hvu (x : X) : v (u x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← he]
    exact ⟨x, rfl⟩
  let q := r.comp (LinearMap.id - s.comp v)
  have huq (y : Y) : u (q y) = y - s (v y) := by
    have hmem : y - s (v y) ∈ LinearMap.range u := by
      rw [he, LinearMap.mem_ker, map_sub, hvs, sub_self]
    obtain ⟨x, hx⟩ := hmem
    change u (r (y - s (v y))) = y - s (v y)
    rw [← hx, hru]
  have hqu (x : X) : q (u x) = x := by
    apply hu
    rw [huq, hvu, map_zero, sub_zero]
  have hsplit : B = (B.comp u).comp q + (B.comp s).comp v := by
    apply LinearMap.ext
    intro y
    change B y = B (u (q y)) + B (s (v y))
    rw [huq, map_sub, sub_add_cancel]
  have hX : q.comp (B.comp u) = A := by
    apply LinearMap.ext
    intro x
    change q (B (u x)) = A x
    rw [← hA, hqu]
  have hZ : v.comp (B.comp s) = C := by
    apply LinearMap.ext
    intro z
    change v (B (s z)) = C z
    rw [hC, hvs]
  rw [hsplit, map_add, LinearMap.trace_comp_comm' q (B.comp u),
    LinearMap.trace_comp_comm' v (B.comp s), hX, hZ]

private theorem cv_page {E I Y : Type} [Field E] [Fintype I]
    [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y]
    (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module E (X i)]
    [∀ i, FiniteDimensional E (X i)] (A : Module.End E Y)
    (B : ∀ i, Module.End E (X i)) (w : I → E)
    (u : ∀ i, X i →ₗ[E] Y) (v : ∀ i, Y →ₗ[E] X i)
    (hu : ∀ x, ∑ i, u i (v i x) = x)
    (hv : ∀ i x, v i (A (u i x)) = w i • (B i x)) :
    LinearMap.trace E Y A = ∑ i, w i * LinearMap.trace E (X i) (B i) := by
  have hsplit : A = ∑ i, (A.comp (u i)).comp (v i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simpa only [LinearMap.comp_apply, map_sum] using (congrArg A (hu x)).symm
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (v i).comp (A.comp (u i)) = w i • B i := by
    apply LinearMap.ext
    intro x
    exact hv i x
  rw [LinearMap.trace_comp_comm' (v i) (A.comp (u i)), hi, map_smul, smul_eq_mul]

private theorem cv_binom {E : Type} [Field E] {m : ℕ} (f : Finset (Fin m) → E)
    (h : ∀ a, f a = 26 ^ (m - a.card) * f Finset.univ) :
    (∑ a : Finset (Fin m), (-1 : E) ^ a.card * f a) = 25 ^ m * f Finset.univ := by
  have hs := Fintype.prod_add (fun _ : Fin m => (-1 : E)) (fun _ => (26 : E))
  simp only [Finset.prod_const, Finset.card_univ, Finset.card_compl, Fintype.card_fin,
    show (-1 : E) + 26 = 25 by ring] at hs
  rw [hs, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [h a, mul_assoc]

-- Multilinearity in the rows separates the rows of -M from the identity rows.
private theorem cv_det_expand {E n : Type} [Field E] [Fintype n] [DecidableEq n]
    (M : Matrix n n E) :
    (1 - M).det = ∑ s : Finset n, (-1 : E) ^ s.card *
      (M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det := by
  rw [sub_eq_add_neg, add_comm]
  let D : (n → E) [⋀^n]→ₗ[E] E := Matrix.detRowAlternating
  change D ((-M).row + (1 : Matrix n n E).row) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl ?_
  intro s _
  have h := Matrix.det_piecewise_one_eq_submatrix_det (-M) s
  simp only [Matrix.submatrix_neg, Pi.neg_apply, Matrix.det_neg, Fintype.card_coe] at h
  exact h

private theorem cv_det {E : Type} [Field E] {m : ℕ}
    (a : Finset (Fin m)) (P : Matrix (Fin m) (Fin m) E) :
    (1 - P.submatrix (fun i : ↥a => i.val) (fun i : ↥a => i.val)).det =
      ∑ b ∈ a.powerset, (-1 : E) ^ b.card *
        (P.submatrix (fun i : ↥b => i.val) (fun i : ↥b => i.val)).det := by
  rw [cv_det_expand]
  let e : ↥a ↪ Fin m := Function.Embedding.subtype (fun x => x ∈ a)
  refine Finset.sum_bij (fun s _ => s.map e) ?_ ?_ ?_ ?_
  · intro s _
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact i.property
  · intro s _ t _ h
    exact Finset.map_injective e h
  · intro b hb
    refine ⟨b.subtype (fun i => i ∈ a), Finset.mem_univ _, ?_⟩
    exact Finset.subtype_map_of_mem (p := fun i => i ∈ a)
      (fun _ hi => Finset.mem_powerset.mp hb hi)
  · intro s _
    rw [Finset.card_map]
    apply congrArg ((-1 : E) ^ s.card * ·)
    exact Matrix.det_submatrix_equiv_self (Finset.equivMap (f := e) (s := s))
      (P.submatrix (fun i : ↥(s.map e) => i.val) (fun i : ↥(s.map e) => i.val))

private theorem cv_sign {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.sign = (-1 : ℤˣ) ^
      ((Equiv.Perm.finPairsLT n).filter (fun q => π q.1 ≤ π q.2)).card := by
  have hs : π.sign = π.signAux := by
    refine π.swap_induction_on (by simp) fun ρ i j hne heq => ?_
    rw [Equiv.Perm.signAux_mul, Equiv.Perm.sign_mul, heq, Equiv.Perm.sign_swap hne,
      Equiv.Perm.signAux_swap hne]
  rw [hs, Equiv.Perm.signAux, ← Finset.prod_const, Finset.prod_filter]

private theorem cv_minor {E : Type} [Field E] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (a : Finset (Fin m)) :
    (Matrix.of (fun i j : ↥a => if σ i.val = j.val then (1 : E) else 0)).det =
      if (∀ i, i ∈ a ↔ σ i ∈ a) then (-1 : E) ^
        ((a ×ˢ a).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card else 0 := by
  classical
  by_cases hfix : ∀ i, i ∈ a ↔ σ i ∈ a
  · rw [ite_eq_left hfix]
    let τ : Equiv.Perm ↥a :=
      Equiv.subtypeEquiv (p := fun i => i ∈ a) (q := fun i => i ∈ a) σ hfix
    have hmat : Matrix.of (fun i j : ↥a => if σ i.val = j.val then (1 : E) else 0) =
        (1 : Matrix ↥a ↥a E).submatrix τ id := by
      ext i j
      have heq : σ i.val = j.val ↔ τ i = j :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, heq]
    let e : Fin a.card ≃o ↥a := a.orderIsoOfFin rfl
    let π : Equiv.Perm (Fin a.card) := (e.toEquiv.trans τ).trans e.toEquiv.symm
    have he (i j : Fin a.card) : (e i).val < (e j).val ↔ i < j := e.lt_iff_lt
    have hp (i : Fin a.card) : (e (π i)).val = σ (e i).val := by
      change (e (e.symm (τ (e i)))).val = _
      rw [e.apply_symm_apply]
      rfl
    have hσ (i j : Fin a.card) : σ (e i).val < σ (e j).val ↔ π i < π j := by
      rw [← hp, ← hp]
      exact he _ _
    have hc : ((Equiv.Perm.finPairsLT a.card).filter (fun q => π q.1 ≤ π q.2)).card =
        ((a ×ˢ a).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card := by
      refine Finset.card_bij (fun q _ => ((e q.2).val, (e q.1).val)) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hq₁, hq₂⟩ := Finset.mem_filter.mp hq
        have hl := Equiv.Perm.mem_finPairsLT.mp hq₁
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(e q.2).property, (e q.1).property⟩,
            (he _ _).mpr hl, (hσ _ _).mpr (lt_of_le_of_ne hq₂ (fun h => hl.ne' (π.injective h)))⟩
      · rintro ⟨i, j⟩ _ ⟨u, v⟩ _ hab
        have hi : i = u := e.injective (Subtype.ext (congrArg Prod.snd hab))
        have hj : j = v := e.injective (Subtype.ext (congrArg Prod.fst hab))
        subst u
        subst v
        rfl
      · rintro ⟨i, j⟩ hij
        obtain ⟨hm, hl, hr⟩ := Finset.mem_filter.mp hij
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
        obtain ⟨u, hu⟩ := e.surjective ⟨i, hi⟩
        obtain ⟨v, hv⟩ := e.surjective ⟨j, hj⟩
        have hui : (e u).val = i := congrArg Subtype.val hu
        have hvj : (e v).val = j := congrArg Subtype.val hv
        refine ⟨⟨v, u⟩, Finset.mem_filter.mpr
          ⟨Equiv.Perm.mem_finPairsLT.mpr ((he u v).mp ?_), ((hσ v u).mp ?_).le⟩, Prod.ext hui hvj⟩
        · rw [hui, hvj]
          exact hl
        · rw [hui, hvj]
          exact hr
    have hsign : τ.sign = π.sign :=
      (Equiv.Perm.sign_trans_trans_symm τ e.toEquiv).symm
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one, hsign, cv_sign π, hc]
    simp
  · rw [ite_eq_right hfix]
    obtain ⟨i, hi⟩ := not_forall.mp hfix
    by_cases hin : i ∈ a
    · have hout : σ i ∉ a := fun h => hi ⟨fun _ => h, fun _ => hin⟩
      apply Matrix.det_eq_zero_of_row_eq_zero (⟨i, hin⟩ : ↥a)
      intro j
      exact ite_eq_right (show σ i ≠ j.val from fun h => hout (h.symm ▸ j.property))
    · have him : σ i ∈ a := by
        by_contra ho
        exact hi (iff_of_false hin ho)
      apply Matrix.det_eq_zero_of_column_eq_zero (⟨σ i, him⟩ : ↥a)
      intro j
      exact ite_eq_right (show σ j.val ≠ σ i from fun h => hin ((σ.injective h) ▸ j.property))

private theorem cv_cancel {E : Type} [Field E] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (a : Finset (Fin m)) (v : E) : (by
    classical
    let fixed := fun b : Finset (Fin m) => ∀ i, i ∈ b ↔ σ i ∈ b
    let sign := fun b : Finset (Fin m) => (-1 : E) ^
      ((b ×ˢ b).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card
    exact (∑ b : Finset (Fin m),
      (if b ⊆ a ∧ fixed a ∧ fixed b then sign b else 0) * ((-1 : E) ^ b.card * v)) =
       if a = ∅ then v else 0) := by
  classical
  let P : Matrix (Fin m) (Fin m) E := Matrix.of fun i j => if σ i = j then 1 else 0
  let fixed := fun b : Finset (Fin m) => ∀ i, i ∈ b ↔ σ i ∈ b
  let sign := fun b : Finset (Fin m) => (-1 : E) ^
      ((b ×ˢ b).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card
  let M := fun b : Finset (Fin m) => P.submatrix (fun i : ↥b => i.val) (fun i : ↥b => i.val)
  change (∑ b : Finset (Fin m),
    (if b ⊆ a ∧ fixed a ∧ fixed b then sign b else 0) * ((-1 : E) ^ b.card * v)) = _
  by_cases ha : a = ∅
  · subst a
    rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp [fixed,sign]
    · intro b _ hb
      simp [hb]
    · simp
  rw [ite_eq_right ha]
  by_cases hf : fixed a
  · have hdet : (1 - M a).det = 0 := by
      by_contra hn
      have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
        ((1 - M a).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
      have hv : (1 - M a).mulVec (fun _ => (1 : E)) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        funext i
        let t : ↥a := ⟨σ i.val, (hf i.val).mp i.property⟩
        symm
        rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single t]
        · simp [M, P, t]
        · intro j _ hj
          have he : σ i.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
          simp [M,P,he]
        · simp
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ha
      exact (one_ne_zero : (1 : E) ≠ 0) (congrFun (hinj (hv.trans (Matrix.mulVec_zero _).symm)) ⟨i,hi⟩)
    have hmain := cv_det a P
    change (1 - M a).det = ∑ b ∈ a.powerset, (-1 : E) ^ b.card * (M b).det at hmain
    rw [hdet] at hmain
    calc
      _ = ∑ b ∈ a.powerset,
          (if b ⊆ a ∧ fixed a ∧ fixed b then sign b else 0) * ((-1 : E) ^ b.card * v) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro b _ hb
        have hns : ¬ b ⊆ a := fun h => hb (Finset.mem_powerset.mpr h)
        simp [hns]
      _ = ∑ b ∈ a.powerset, ((-1 : E) ^ b.card * (M b).det) * v := by
        apply Finset.sum_congr rfl
        intro b hb
        have hm : (M b).det = if fixed b then sign b else 0 := cv_minor σ b
        rw [hm]
        by_cases h : fixed b <;> simp [hf,h,Finset.mem_powerset.mp hb,mul_assoc,mul_left_comm]
      _ = 0 := by rw [← Finset.sum_mul, ← hmain, zero_mul]
  · simp [hf]
set_option maxHeartbeats 800000 in

theorem Conjectures.LanglandsBridges.ConicDiagonalVirtualCharacter : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let E := AlgebraicClosure (Padic p)
      let Op := Σ n : ℕ, Module.End E (Fin n → E)
      let V := fun x : Op => Fin x.1 → E
      let Gr := Bool → Op
      let χ := fun X : Gr =>
        LinearMap.trace E (V (X false)) (X false).2 -
        LinearMap.trace E (V (X true)) (X true).2
      ∀ ses : Op → Op → Op → Prop, ses = (fun X Y Z =>
        ∃ (u : V X →ₗ[E] V Y) (v : V Y →ₗ[E] V Z),
          Function.Injective u ∧ Function.Surjective v ∧
          LinearMap.range u = LinearMap.ker v ∧
          (∀ x, u (X.2 x) = Y.2 (u x)) ∧ (∀ y, v (Y.2 y) = Z.2 (v y))) →
      let step := fun X Y : Gr =>
        ∃ Z B : Gr, ∀ i : Bool, ses (B i) (Z i) (Y i) ∧ ses (Z i) (X i) (B (!i))
      ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)),
        let A := Finset (Fin m)
        let fixed := fun a : A => ∀ i, i ∈ a ↔ σ i ∈ a
        let sign := fun a : A => (-1 : E) ^
          ((a ×ˢ a).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card
        let shift := fun (X : Gr) (a : A) (i : Bool) => X (if Even a.card then i else !i)
        ∀ splitPage : Gr → (A × A → Gr) → (A × A → E) → Prop,
          splitPage = (fun X W w => ∀ i : Bool,
            ∃ (u : ∀ a, V (W a i) →ₗ[E] V (X i))
              (v : ∀ a, V (X i) →ₗ[E] V (W a i)),
              (∀ x, ∑ a, u a (v a x) = x) ∧
              ∀ a x, v a ((X i).2 (u a x)) = w a • ((W a i).2 x)) →
        ∀ (T J : A → Gr) (C D F : Gr),
          splitPage C (fun ab => shift (T ab.1) ab.1)
            (fun ab => if ab.2 = ∅ ∧ fixed ab.1 then sign ab.1 else 0) →
          splitPage D (fun ab => shift (J ab.1) ab.2)
            (fun ab => if ab.2 ⊆ ab.1 ∧ fixed ab.1 ∧ fixed ab.2 then sign ab.2 else 0) →
          Relation.ReflTransGen step C F → Relation.ReflTransGen step D F →
          χ (J ∅) =
            (∑ a : A, if fixed a then (-1 : E) ^ a.card * sign a * χ (T a) else 0) ∧
          (σ = 1 → (∀ a : A, χ (T a) = 26 ^ (m - a.card) * χ (T Finset.univ)) →
             χ (J ∅) = 25 ^ m * χ (T Finset.univ))) := by
  classical
  intro p _ _ E Op V Gr χ ses hses step m σ A fixed sign shift splitPage hsplit T J C D F hC hD hCF hDF
  let tr := fun X : Op => LinearMap.trace E (V X) X.2
  have htrace (X Y Z : Op) (h : ses X Y Z) : tr Y = tr X + tr Z := by
    rw [hses] at h
    obtain ⟨u,v,hu,hv,he,hx,hz⟩ := h
    exact cv_trace X.2 Y.2 Z.2 u v hu hv he hx hz
  have same (X Y : Gr) (h : step X Y) : χ X = χ Y := by
    obtain ⟨U,B,hb⟩ := h
    have hf : tr (X false) = tr (U false) + tr (B true) := htrace _ _ _ (hb false).2
    have ht : tr (X true) = tr (U true) + tr (B false) := htrace _ _ _ (hb true).2
    change tr (X false) - tr (X true) = tr (Y false) - tr (Y true)
    rw [hf, ht, htrace _ _ _ (hb false).1, htrace _ _ _ (hb true).1]
    ring
  have path (X Y : Gr) (h : Relation.ReflTransGen step X Y) : χ X = χ Y := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (same _ _ h)
  have page (X : Gr) (W : A × A → Gr) (w : A × A → E) (hx : splitPage X W w) :
      χ X = ∑ a : A, ∑ b : A, w (a,b) * χ (W (a,b)) := by
    rw [hsplit] at hx
    have part (i : Bool) : tr (X i) = ∑ a, w a * tr (W a i) := by
      obtain ⟨u,v,hu,hv⟩ := hx i
      exact cv_page (fun a => V (W a i)) (X i).2 (fun a => (W a i).2) w u v hu hv
    change tr (X false) - tr (X true) = _
    rw [part, part, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (mul_sub _ _ _).symm
  have hshift (X : Gr) (a : A) : χ (shift X a) = (-1 : E) ^ a.card * χ X := by
    change tr (shift X a false) - tr (shift X a true) =
      (-1 : E) ^ a.card * (tr (X false) - tr (X true))
    by_cases he : Even a.card
    · simp [shift,he,he.neg_one_pow]
    · have ho := Nat.not_even_iff_odd.mp he
      simp [shift,he,ho.neg_one_pow]
  have hc : χ C = ∑ a : A, if fixed a then (-1 : E) ^ a.card * sign a * χ (T a) else 0 := by
    rw [page _ _ _ hC]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (∅ : A)]
    · by_cases h : fixed a <;> simp [h,hshift,mul_left_comm,mul_assoc]
    · intro b _ h
      simp [h]
    · simp
  have hd : χ D = χ (J ∅) := by
    rw [page _ _ _ hD]
    calc
      _ = ∑ a : A, if a = ∅ then χ (J a) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [hshift]
        exact cv_cancel σ a (χ (J a))
      _ = _ := by simp
  have hsum := hd.symm.trans ((path _ _ hDF).trans ((path _ _ hCF).symm.trans hc))
  refine ⟨hsum,?_⟩
  intro he hh
  rw [hsum, ← cv_binom (fun a => χ (T a)) hh]
  refine Finset.sum_congr rfl ?_
  intro a _
  have hfixed : fixed a := by simp [fixed,he]
  have hs : sign a = 1 := by
    have hz : ((a ×ˢ a).filter (fun ij => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hx
      rw [he] at hr
      exact hl.not_gt hr
    dsimp only [sign]
    rw [hz, Finset.card_empty, pow_zero]
  rw [ite_eq_left hfixed,hs,mul_one]
