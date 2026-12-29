import Mathlib

namespace PoleGermObstr

theorem deriv_conj {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (ψ : A ≃ₐ[k] B) (l : Derivation k A A) :
    ∃ l' : Derivation k B B, ∀ x : A, l' (ψ x) = ψ (l x) := by
  refine ⟨Derivation.mk' ((ψ.toLinearMap.comp (l : A →ₗ[k] A)).comp ψ.symm.toLinearMap) ?_, ?_⟩
  · intro x y
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, Derivation.leibniz,
      smul_eq_mul, map_add, AlgEquiv.apply_symm_apply, Derivation.coeFn_coe]
  · intro x
    show ((ψ.toLinearMap.comp (l : A →ₗ[k] A)).comp ψ.symm.toLinearMap) (ψ x) = ψ (l x)
    simp

end PoleGermObstr

open PoleGermObstr in
theorem Conjectures.LanglandsBridges.NonproportionalPoleGermObstruction : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field K] [CharP K 2]
      [Algebra k K] (V W : Submodule k K) (c : K)
      (m w : ℕ) (a b : Fin m → K →ₗ[k] k) (s : Fin m → k),
      0 < w → 32*w < m → (∀ x : K, x^2 ≠ c) →
      let e := fun i : Fin m => fun x : ↥V × ↥W => a i x.1.val + s i * b i x.2.val
      (∀ S : Finset (Fin m), 24*w < S.card → ∀ x : ↥V × ↥W,
        (∀ i ∈ S, e i x = 0) → x.1.val ^ 2 + c * x.2.val ^ 2 = 0) →
      let good := fun z : Fin m → k =>
        (∀ i, z i ≠ 0) ∧ ∀ x, (∑ i, z i * e i x) = 0
      let prop := fun z y : Fin m → k => ∃ t : k, t ≠ 0 ∧ y = t • z
      (∃ z y, good z ∧ good y ∧ ¬ prop z y) ∧
      (∀ z y, good z → good y → ¬ prop z y →
        ∀ (A B R I : Type) [CommRing A] [CommRing B] [CommRing R]
          [Algebra k A] [Algebra k B] [Algebra k R]
          (u : R →ₐ[k] A) (v : R →ₐ[k] B) (f : A) (g : B)
          (d : I → Derivation k R R)
          (D : I → Derivation k A A) (E : I → Derivation k B B),
          (∀ i x, D i (u x) = u (d i x) ∧ E i (v x) = v (d i x)) →
          let P := Ideal.span {t : A | ∃ l : Derivation k A A, (∀ x, l (u x) = 0) ∧ l f = t}
          let Q := Ideal.span {t : B | ∃ l : Derivation k B B, (∀ x, l (v x) = 0) ∧ l g = t}
          let r := Ideal.Quotient.mk P
          let h := Ideal.Quotient.mk Q
          (∀ θ : (A ⧸ P) ≃ₐ[k] (B ⧸ Q), (∀ x, θ (r (u x)) = h (v x)) →
            (∀ i, θ (r (D i f)) = h (E i g)) → prop z y) →
          ¬ ∃ φ : A ≃ₐ[k] B, (∀ x, φ (u x) = v x) ∧ φ f = g)) := by
  intro k K _ _ _ _ _ _ V W c m w a b s hw hm hc e hS good prop
  classical
  have hnsq : ∀ x : ↥V × ↥W, x.1.val ^ 2 + c * x.2.val ^ 2 = 0 → x = 0 := by
    intro x hx
    have h2 : (x.2 : K) = 0 := by
      by_contra hne
      apply hc ((x.1 : K) / x.2)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hne)]
      have h3 : (x.1 : K) ^ 2 = -(c * (x.2 : K) ^ 2) := eq_neg_of_add_eq_zero_left hx
      rw [h3, CharTwo.neg_eq]
    have h1 : (x.1 : K) = 0 := by
      rw [h2] at hx
      simpa using hx
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  let E : Fin m → Module.Dual k (↥V × ↥W) := fun i =>
    (a i).comp (V.subtype.comp (LinearMap.fst k ↥V ↥W)) +
      s i • (b i).comp (W.subtype.comp (LinearMap.snd k ↥V ↥W))
  have hE : ∀ i x, E i x = e i x := by
    intro i x
    simp [E, e]
  have hvec : ∀ (i : Fin m) (S : Finset (Fin m)), 24 * w < S.card → i ∉ S →
      ∃ y : Fin m → k, (∀ x, ∑ l, y l * e l x = 0) ∧ y i = 1 ∧
        ∀ l, l ∉ S → l ≠ i → y l = 0 := by
    intro i S hSc hiS
    let T : (↥V × ↥W) →ₗ[k] (Fin m → k) := LinearMap.pi (fun l => if l ∈ S then E l else 0)
    have hTx : ∀ x l, T x l = if l ∈ S then e l x else 0 := by
      intro x l
      by_cases hl : l ∈ S
      · simp [T, hl, hE]
      · simp [T, hl]
    have hT : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      apply hnsq x
      apply hS S hSc x
      intro l hl
      have h1 := congrFun hx l
      rw [hTx, if_pos hl] at h1
      exact h1
    obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective hT (E i)
    have h1 : ∀ x, e i x =
        ∑ l, (if l ∈ S then φ (fun j => if l = j then 1 else 0) else 0) * e l x := by
      intro x
      rw [← hE, ← hφ, LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ φ (T x)]
      apply Finset.sum_congr rfl
      intro l _
      rw [hTx]
      by_cases hl : l ∈ S
      · rw [if_pos hl, if_pos hl, smul_eq_mul, mul_comm]
      · rw [if_neg hl, if_neg hl, zero_smul, zero_mul]
    refine ⟨fun l => (if l = i then 1 else 0) -
      (if l ∈ S then φ (fun j => if l = j then 1 else 0) else 0), ?_, ?_, ?_⟩
    · intro x
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h1]
      simp
    · simp [hiS]
    · intro l hl hli
      simp [hl, hli]
  have hcardErase : ∀ i : Fin m, 24 * w < (Finset.univ.erase i).card := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hfullT : ∀ T : Finset (Fin m), ∃ z : Fin m → k,
      (∀ x, ∑ l, z l * e l x = 0) ∧ ∀ l ∈ T, z l ≠ 0 := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · exact ⟨0, fun x => by simp, fun l hl => by simp at hl⟩
    · intro i T _ ih
      obtain ⟨z, hz, hzT⟩ := ih
      obtain ⟨y, hy, hyi, -⟩ := hvec i (Finset.univ.erase i) (hcardErase i) (by simp)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert i T).image (fun l => -z l / y l))
      refine ⟨fun l => z l + t * y l, ?_, ?_⟩
      · intro x
        show ∑ l, (z l + t * y l) * e l x = 0
        have h1 : ∑ l, (z l + t * y l) * e l x = ∑ l, z l * e l x + t * ∑ l, y l * e l x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [h1, hz x, hy x, mul_zero, add_zero]
      · intro l hl hzero0
        have hzero : z l + t * y l = 0 := hzero0
        by_cases hyl : y l = 0
        · have hli : l ≠ i := by
            intro hli
            rw [hli, hyi] at hyl
            exact one_ne_zero hyl
          have hlT : l ∈ T := (Finset.mem_insert.mp hl).resolve_left hli
          rw [hyl, mul_zero, add_zero] at hzero
          exact hzT l hlT hzero
        · apply ht
          rw [Finset.mem_image]
          refine ⟨l, hl, ?_⟩
          rw [div_eq_iff hyl]
          linear_combination -hzero
  have hm2 : 2 ≤ m := by omega
  obtain ⟨z, hz, hzfull⟩ := hfullT Finset.univ
  obtain ⟨i0, j0, hij⟩ : ∃ i0 j0 : Fin m, i0 ≠ j0 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hS2 : 24 * w < ((Finset.univ.erase i0).erase j0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨y', hy', hy'i, hy'0⟩ := hvec i0 ((Finset.univ.erase i0).erase j0) hS2 (by simp)
  have hy'j : y' j0 = 0 := hy'0 j0 (by simp) hij.symm
  obtain ⟨t, ht⟩ :=
    Infinite.exists_notMem_finset (insert 0 (Finset.univ.image (fun l => -z l / y' l)))
  have ht0 : t ≠ 0 := fun h0 => ht (by rw [h0]; exact Finset.mem_insert_self _ _)
  have hyfull : ∀ l, z l + t * y' l ≠ 0 := by
    intro l hzero
    by_cases hyl : y' l = 0
    · rw [hyl, mul_zero, add_zero] at hzero
      exact hzfull l (Finset.mem_univ l) hzero
    · apply ht
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨l, Finset.mem_univ l, ?_⟩
      rw [div_eq_iff hyl]
      linear_combination -hzero
  have hyann : ∀ x, ∑ l, (z l + t * y' l) * e l x = 0 := by
    intro x
    have h1 : ∑ l, (z l + t * y' l) * e l x = ∑ l, z l * e l x + t * ∑ l, y' l * e l x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [h1, hz x, hy' x, mul_zero, add_zero]
  refine ⟨⟨z, fun l => z l + t * y' l, ⟨fun l => hzfull l (Finset.mem_univ l), hz⟩,
    ⟨hyfull, hyann⟩, ?_⟩, ?_⟩
  · rintro ⟨t', _, hyt⟩
    have hj := congrFun hyt j0
    have hi := congrFun hyt i0
    simp only [Pi.smul_apply, smul_eq_mul] at hj hi
    rw [hy'j, mul_zero, add_zero] at hj
    rw [hy'i, mul_one] at hi
    have hzj := hzfull j0 (Finset.mem_univ _)
    have ht1 : t' = 1 := by
      have h3 : (t' - 1) * z j0 = 0 := by linear_combination -hj
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linear_combination h4
      · exact absurd h4 hzj
    rw [ht1, one_mul] at hi
    exact ht0 (by linear_combination hi)
  · intro z y _ _ hnp A B R I _ _ _ _ _ _ u v f g d D E hDE P Q r h hθ
    rintro ⟨φ, hφu, hφf⟩
    apply hnp
    have hφu' : ∀ x, φ.symm (v x) = u x := by
      intro x
      rw [← hφu x, AlgEquiv.symm_apply_apply]
    have hφf' : φ.symm g = f := by
      rw [← hφf, AlgEquiv.symm_apply_apply]
    have hPQ : Q = Ideal.map (φ : A →+* B) P := by
      apply le_antisymm
      · show Ideal.span _ ≤ _
        rw [Ideal.span_le]
        rintro t ⟨l, hl0, rfl⟩
        obtain ⟨l', hl'⟩ := deriv_conj φ.symm l
        have hmem : l' f ∈ P := by
          show l' f ∈ Ideal.span _
          apply Ideal.subset_span
          refine ⟨l', fun x => ?_, rfl⟩
          rw [← hφu' x, hl', hl0, map_zero]
        have heq : l g = (φ : A →+* B) (l' f) := by
          rw [← hφf', hl']
          simp
        rw [SetLike.mem_coe, heq]
        exact Ideal.mem_map_of_mem _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        show Ideal.span _ ≤ _
        rw [Ideal.span_le]
        rintro t ⟨l, hl0, rfl⟩
        obtain ⟨l', hl'⟩ := deriv_conj φ l
        rw [SetLike.mem_coe, Ideal.mem_comap]
        show _ ∈ Ideal.span _
        apply Ideal.subset_span
        refine ⟨l', fun x => ?_, ?_⟩
        · rw [← hφu x, hl', hl0, map_zero]
        · rw [← hφf, hl']
          rfl
    refine hθ (Ideal.quotientEquivAlg P Q φ hPQ) ?_ ?_
    · intro x
      show (Ideal.quotientEquivAlg P Q φ hPQ) (Ideal.Quotient.mk P (u x)) =
        Ideal.Quotient.mk Q (v x)
      rw [Ideal.quotientEquivAlg_mk, hφu]
    · intro i
      show (Ideal.quotientEquivAlg P Q φ hPQ) (Ideal.Quotient.mk P (D i f)) =
        Ideal.Quotient.mk Q (E i g)
      rw [Ideal.quotientEquivAlg_mk, Ideal.Quotient.eq]
      obtain ⟨l', hl'⟩ := deriv_conj φ (D i)
      show _ ∈ Ideal.span _
      apply Ideal.subset_span
      refine ⟨l' - E i, fun x => ?_, ?_⟩
      · have h1 : l' (v x) = v (d i x) := by
          rw [← hφu x, hl', (hDE i x).1, hφu]
        rw [Derivation.sub_apply, h1, (hDE i x).2, sub_self]
      · rw [Derivation.sub_apply, ← hφf, hl']
