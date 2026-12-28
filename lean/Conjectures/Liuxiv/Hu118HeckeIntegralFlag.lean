import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.Hu118HeckeIntegralFlag : (∀ (K V I : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite I] (O : ValuationSubring K) (T : I → Module.End K V),
  (∀ i j, Commute (T i) (T j)) →
  ((∀ (χ : I → K) (v : V), v ≠ 0 → (∀ i, T i v = χ i • v) → ∀ i, χ i ∈ O) ↔
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ i, ∃ A : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) O,
        A.IsUpperTriangular ∧ A.map (fun x : O => (x : K)) = LinearMap.toMatrix b b (T i))) := by
  intro K V I _ _ _ _ _ _ O T hT
  classical
  letI := Fintype.ofFinite I
  have common (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (F : I → Module.End K W) (hc : ∀ i j, Commute (F i) (F j))
      (s : Finset I) (P : Submodule K W) (hp : P ≠ ⊥)
      (hin : ∀ i, P ≤ P.comap (F i)) :
      ∃ (χ : I → K) (x : W), x ∈ P ∧ x ≠ 0 ∧ ∀ i ∈ s, F i x = χ i • x := by
    induction s using Finset.induction_on generalizing P with
    | empty =>
      obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
      exact ⟨0,x,hx,h0,by simp⟩
    | @insert i s hi ih =>
      haveI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hp
      obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue ((F i).restrict (p := P) (q := P) (fun _ h => hin i h))
      obtain ⟨x,hx,h0⟩ := ha.exists_hasEigenvector
      let Q := P ⊓ Module.End.eigenspace (F i) a
      have hQ : Q ≠ ⊥ := by
        have hm : (x : W) ∈ Q := ⟨x.property, Module.End.mem_eigenspace_iff.mpr
          (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx))⟩
        intro h
        rw [h,Submodule.mem_bot] at hm
        exact h0 (Subtype.ext hm)
      have hq : ∀ j, Q ≤ Q.comap (F j) := by
        intro j y hy
        refine ⟨hin j hy.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
        have e : F i (F j y) = F j (F i y) := DFunLike.congr_fun (hc i j).eq y
        rw [e,Module.End.mem_eigenspace_iff.mp hy.2,map_smul]
      obtain ⟨χ,y,hy,hz,he⟩ := ih Q hQ hq
      refine ⟨Function.update χ i a,y,hy.1,hz,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact Module.End.mem_eigenspace_iff.mp hy.2
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact he j hj
  constructor
  · intro H
    have hinted (i : I) (a : K) (ha : a ∉ O) :
        Function.Injective (T i - a • LinearMap.id : Module.End K V) := by
      rw [← LinearMap.ker_eq_bot]
      change LinearMap.ker (T i - a • (1 : Module.End K V)) = ⊥
      rw [← Module.End.eigenspace_def]
      by_contra h
      have hin : ∀ j, Module.End.eigenspace (T i) a ≤ (Module.End.eigenspace (T i) a).comap (T j) := by
        intro j x hx
        apply Module.End.mem_eigenspace_iff.mpr
        have e : T i (T j x) = T j (T i x) := DFunLike.congr_fun (hT i j).eq x
        rw [e, Module.End.mem_eigenspace_iff.mp hx,map_smul]
      obtain ⟨χ,y,hy,hz,he⟩ := common V T hT Finset.univ _ h hin
      have he' := fun j => he j (Finset.mem_univ j)
      have heq : χ i = a := smul_left_injective K hz ((he' i).symm.trans (Module.End.mem_eigenspace_iff.mp hy))
      exact ha (heq ▸ H χ y hz he' i)
    have flag (n : ℕ) (hn : n ≤ Module.finrank K V) :
        ∃ v : Fin n → V, LinearIndependent K v ∧
        ∀ i j, ∃ c : Fin n → K, (∀ k, c k ∈ O) ∧ (∀ k, j < k → c k = 0) ∧
          (∑ k, c k • v k) = T i (v j) := by
      induction n with
      | zero => exact ⟨0, linearIndependent_empty_type, fun _ j => Fin.elim0 j⟩
      | succ n ih =>
        obtain ⟨v,hv,he⟩ := ih (by omega)
        let P := Submodule.span K (Set.range v)
        have hP : P ≠ ⊤ := by
          intro ht
          have h : n = Module.finrank K P := by simpa only [Fintype.card_fin] using (finrank_span_eq_card hv).symm
          rw [ht,finrank_top] at h
          omega
        have hp : ∀ i, P ≤ P.comap (T i) := by
          intro i
          apply Submodule.span_le.mpr
          rintro _ ⟨j,rfl⟩
          obtain ⟨c,_,_,hc⟩ := he i j
          exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c,hc⟩
        let F := fun i => P.mapQ P (T i) (hp i)
        have hc (i j : I) : Commute (F i) (F j) := by
          show F i * F j = F j * F i
          apply LinearMap.ext
          intro x
          obtain ⟨y,rfl⟩ := P.mkQ_surjective x
          exact congrArg P.mkQ (show T i (T j y) = T j (T i y) from DFunLike.congr_fun (hT i j).eq y)
        haveI : Nontrivial (V ⧸ P) := Submodule.Quotient.nontrivial_iff.mpr hP
        obtain ⟨χ,x,_,hx,heig⟩ := common (V ⧸ P) F hc Finset.univ ⊤ top_ne_bot (by simp)
        obtain ⟨y,rfl⟩ := P.mkQ_surjective x
        have hint (i : I) : χ i ∈ O := by
          by_contra h
          have hs := LinearMap.surjective_of_injective (hinted i (χ i) h)
          have hi : Function.Injective (F i - χ i • LinearMap.id : Module.End K (V ⧸ P)) := by
            apply Module.End.injective_of_surjective
            intro x
            obtain ⟨z,rfl⟩ := P.mkQ_surjective x
            obtain ⟨w,rfl⟩ := hs z
            refine ⟨P.mkQ w,?_⟩
            simp [F,Submodule.mapQ_apply]
          exact hx (hi (by rw [map_zero]; exact sub_eq_zero.mpr (heig i (Finset.mem_univ i))))
        have hcoef (i : I) : ∃ c : Fin n → K, (∑ j, c j • v j) = T i y - χ i • y := by
          apply (Submodule.mem_span_range_iff_exists_fun K).mp
          change _ ∈ P
          rw [← P.ker_mkQ, LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
          exact heig i (Finset.mem_univ i)
        choose c hcoef using hcoef
        obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
          (fun p : I × Fin n => c p.1 p.2)
        let δ : K := (d.val : K)
        have hδ : δ ≠ 0 := by
          exact fun h => nonZeroDivisors.coe_ne_zero d (Subtype.ext h)
        have hcO (i : I) (j : Fin n) : δ * c i j ∈ O := by
          obtain ⟨a,ha⟩ := hd (i,j)
          have heq : (a : K) = δ * c i j := ha
          rw [← heq]
          exact a.property
        refine ⟨Fin.snoc v (δ • y), linearIndependent_finSnoc.mpr ⟨hv, ?_⟩, ?_⟩
        · change δ • y ∉ P
          rw [← P.ker_mkQ, LinearMap.mem_ker,map_smul]
          exact smul_ne_zero hδ hx
        intro i j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · refine ⟨Fin.snoc (fun k => δ * c i k) (χ i),?_,?_,?_⟩
          · intro k
            refine Fin.lastCases ?_ (fun t => ?_) k
            · simpa using hint i
            · simpa using hcO i t
          · intro k hk
            exact False.elim (not_lt_of_ge (Fin.le_last k) hk)
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_last,Fin.snoc_castSucc, mul_smul, ← Finset.smul_sum,hcoef, map_smul]
            rw [smul_comm (χ i) δ, smul_sub, sub_add_cancel]
        · obtain ⟨a,ha,hb,hc⟩ := he i k
          refine ⟨Fin.snoc a 0,?_,?_,?_⟩
          · intro t
            refine Fin.lastCases ?_ (fun l => ?_) t
            · simp
            · simpa using ha l
          · intro t
            refine Fin.lastCases ?_ (fun l => ?_) t
            · simp
            · simp only [Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff]
              exact hb l
          · rw [Fin.sum_univ_castSucc]
            simpa using hc
    obtain ⟨v,hv,he⟩ := flag (Module.finrank K V) le_rfl
    let b := basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin _)
    have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    refine ⟨b, fun i => ?_⟩
    choose c hc hz heq using he i
    refine ⟨Matrix.of fun k j => (⟨c j k,hc j k⟩ : O),?_,?_⟩
    · intro k j hj
      exact Subtype.ext (hz j k hj)
    · ext k j
      rw [LinearMap.toMatrix_apply]
      have hs : (∑ t, c j t • b t) = T i (b j) := by rw [hb]; exact heq j
      rw [← hs]
      exact (congrFun (b.repr_sum_self (c j)) k).symm
  · rintro ⟨b,hb⟩ χ v hv hev i
    obtain ⟨A,htri,hA⟩ := hb i
    have hne : (b.repr v).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (by simpa using hv)
    let j := (b.repr v).support.max' hne
    have hj : b.repr v j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
    have hm := LinearMap.toMatrix_mulVec_repr b b (T i) v
    rw [← hA, hev i, map_smul] at hm
    have he := congrFun hm j
    change (∑ k, (A j k : K) * b.repr v k) = χ i * b.repr v j at he
    rw [Finset.sum_eq_single j] at he
    · rw [← mul_right_cancel₀ hj he]
      exact (A j j).property
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with h|h
      · have ht : A j k = 0 := htri h
        exact mul_eq_zero.mpr (Or.inl (congrArg (fun a : O => (a : K)) ht))
      · have hz : b.repr v k = 0 := by
          by_contra hn
          exact h.not_ge (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hn))
        rw [hz, mul_zero]
    · simp

