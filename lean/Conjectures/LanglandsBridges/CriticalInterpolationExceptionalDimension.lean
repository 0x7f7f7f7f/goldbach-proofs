import Mathlib

/-!
For the first locus take full column minors. On the simultaneous zero rows
the last parameter block satisfies independent equations. Normalize a basis
of the parameter span by one nonzero element. One free coordinate per row,
plus an extra coordinate on each simultaneous zero row, now generates the
field of coordinates over these parameters.

For the second locus a left inverse recovers the auxiliary vector from
the first equations. All coordinate cubes lie in the span of its entries.
-/

namespace LBInt
open Matrix Module

variable {k K I J : Type} [Field k] [Field K] [Fintype J]

theorem inj_mulVec_iff (M : Matrix I J k) :
    Function.Injective M.mulVec ↔ ∀ v, M.mulVec v = 0 → v = 0 :=
  (LinearMap.ker_eq_bot (f := M.mulVecLin)).symm.trans LinearMap.ker_eq_bot'

theorem row_selection [Fintype I] [DecidableEq J] {M : Matrix I J k}
    (h : Function.Injective M.mulVec) :
    ∃ r : J → I, (M.submatrix r id).det ≠ 0 := by
  classical
  have hc : finrank k (Submodule.span k (Set.range M.row)) = Fintype.card J := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank,
      LinearMap.finrank_range_of_inj (show Function.Injective M.mulVecLin from h),
      Module.finrank_pi]
  obtain ⟨f, hf, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range M.row)
  let e := Fintype.equivOfCardEq (α := J)
    (β := Fin (finrank k (Submodule.span k (Set.range M.row)))) (by simp [hc])
  choose r hr using hf
  let A := M.submatrix (r ∘ e) id
  have hrow : A.row = f ∘ e := by
    funext i
    exact hr (e i)
  have hli' : LinearIndependent k A.row := hrow.symm ▸ hli.comp e e.injective
  have hA : Function.Injective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hli'.mulVec_surjective
  refine ⟨r ∘ e, fun hz => ?_⟩
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hv ((inj_mulVec_iff A).mp hA v he)

theorem all_minors [Fintype I] [DecidableEq J] (M : Matrix I J k) :
    (∃ v, v ≠ 0 ∧ M.mulVec v = 0) ↔ ∀ r : J → I, (M.submatrix r id).det = 0 := by
  constructor
  · rintro ⟨v, hv, he⟩ r
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    funext i
    exact congrFun he (r i)
  · intro h
    by_contra! he
    obtain ⟨r, hr⟩ := row_selection ((inj_mulVec_iff M).mpr
      (fun v hz => by_contra fun hv => he v hv hz))
    exact hr (h r)

theorem inj_map [Fintype I] (ι : k →+* K) {M : Matrix I J k}
    (h : Function.Injective M.mulVec) : Function.Injective (M.map ι).mulVec := by
  classical
  obtain ⟨r, hr⟩ := row_selection h
  apply (inj_mulVec_iff _).mpr
  intro v he
  by_contra hv
  have hz := (all_minors (M.map ι)).mp ⟨v, hv, he⟩ r
  apply hr
  apply ι.injective
  rw [map_zero, ι.map_det]
  exact hz

end LBInt

namespace LBInt

noncomputable section
open Matrix MvPolynomial
variable {k K I U V W : Type} [Field k] [Field K] [Algebra k K]
  [Fintype I] [Fintype U] [Fintype V] [Fintype W]

def block (A : Matrix I U k) (B : Matrix I V k) (D : Matrix I W k) :
    Matrix I (U ⊕ V ⊕ W) (MvPolynomial (I ⊕ I) k) :=
  Matrix.of fun i => Sum.elim
    (fun j => C (A i j) * X (Sum.inl i))
    (Sum.elim (fun j => C (B i j) * X (Sum.inr i)) (fun j => C (D i j)))

omit [Fintype I] in
theorem block_on_vec (A : Matrix I U k) (B : Matrix I V k) (D : Matrix I W k) (x y : I → K)
    (z : U ⊕ V ⊕ W → K) :
    ((block A B D).map (aeval (Sum.elim x y) : MvPolynomial (I ⊕ I) k →ₐ[k] K)).mulVec z =
      (A.map (algebraMap k K)).mulVec (fun j => z (.inl j)) * x +
      (B.map (algebraMap k K)).mulVec (fun j => z (.inr (.inl j))) * y +
      (D.map (algebraMap k K)).mulVec (fun j => z (.inr (.inr j))) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    block, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, map_mul, aeval_C, aeval_X,
    Pi.add_apply, Pi.mul_apply, Finset.sum_mul]
  simp only [mul_right_comm _ (x i), mul_right_comm _ (y i), add_assoc]

theorem l_closed (A : Matrix I U k) (B : Matrix I V k) (D : Matrix I W k) :
    ∃ F : Finset (MvPolynomial (I ⊕ I) k),
      ∀ (L : Type) [Field L] [Algebra k L] (x y : I → L),
      let ι := algebraMap k L
      (∃ (u : U → L) (v : V → L) (t : W → L),
        ¬ (u = 0 ∧ v = 0 ∧ t = 0) ∧
        (A.map ι).mulVec u * x + (B.map ι).mulVec v * y + (D.map ι).mulVec t = 0) ↔
      ∀ f ∈ F, MvPolynomial.aeval (Sum.elim x y) f = 0 := by
  classical
  let M := block A B D
  refine ⟨Finset.univ.image (fun r : U ⊕ V ⊕ W → I => (M.submatrix r id).det), ?_⟩
  intro L _ _ x y ι
  let φ : MvPolynomial (I ⊕ I) k →ₐ[k] L := aeval (Sum.elim x y)
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, AlgHom.map_det]
  change _ ↔ ∀ r : U ⊕ V ⊕ W → I, ((M.map φ).submatrix r id).det = 0
  rw [← all_minors]
  constructor
  · rintro ⟨u, v, t, hz, he⟩
    refine ⟨Sum.elim u (Sum.elim v t), ?_, ?_⟩
    · intro h
      exact hz ⟨funext fun j => congrFun h (.inl j),
        funext fun j => congrFun h (.inr (.inl j)),
        funext fun j => congrFun h (.inr (.inr j))⟩
    · exact (block_on_vec A B D x y _).trans he
  · rintro ⟨z, hz, he⟩
    refine ⟨fun j => z (.inl j), fun j => z (.inr (.inl j)), fun j => z (.inr (.inr j)),
      ?_, (block_on_vec A B D x y z).symm.trans he⟩
    rintro ⟨hu, hv, ht⟩
    apply hz
    funext i
    rcases i with i | (i | i)
    · exact congrFun hu i
    · exact congrFun hv i
    · exact congrFun ht i

end
end LBInt

namespace LBInt
open Matrix Module
variable {k K I J : Type} [Field k] [Field K] [Algebra k K]

-- The algebraic matroid counts independent coordinates in a generated field.
theorem card_le_of_adjoin {z : I → K} [Fintype I] (hz : AlgebraicIndependent k z)
    {H : Finset K} (hmem : ∀ i, z i ∈ IntermediateField.adjoin k (H : Set K)) :
    Fintype.card I ≤ H.card := by
  classical
  let M := AlgebraicIndependent.matroid k K
  have hi : M.Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range
  have hc : Set.range z ⊆ M.closure (H : Set K) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (Subalgebra.mem_algebraicClosure _ _).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp
        (isAlgebraic_algebraMap (A := K)
          (⟨z i, hmem i⟩ : IntermediateField.adjoin k (H : Set K))))
  have h := hi.encard_le_eRk_of_subset hc
  rw [M.eRk_closure_eq] at h
  have hl := h.trans (M.eRk_le_encard _)
  rw [hz.injective.encard_range, ENat.card_eq_coe_fintype_card,
    Set.encard_coe_eq_coe_finsetCard] at hl
  exact_mod_cast hl

-- Independent linear equations on the parameter tuple lower its span dimension.
theorem parameter_rank [Fintype I] [Fintype J] (M : Matrix I J k)
    (hs : Function.Surjective M.mulVec) (p : J → K)
    (hp : (M.map (algebraMap k K)).mulVec p = 0) :
    finrank k (Submodule.span k (Set.range p)) + Fintype.card I ≤ Fintype.card J := by
  let f := Fintype.linearCombination k p
  have hle : Submodule.span k (Set.range M.row) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [f, Fintype.linearCombination_apply, Matrix.row_apply, Algebra.smul_def]
    exact congrFun hp i
  have h := Submodule.finrank_mono hle
  rw [← M.rank_eq_finrank_span_row, Matrix.mulVec_surjective_iff_rank_eq_card.mp hs] at h
  rw [← Fintype.range_linearCombination, ← Module.finrank_pi k (ι := J)]
  exact (Nat.add_le_add_left h _).trans_eq f.finrank_range_add_finrank_ker

-- Divide every coordinate by the same nonzero basis element, which removes
-- one generator while preserving all homogeneous equations on the tuple.
theorem normalize_parameters [Fintype J] (k : Type) [Field k] [Algebra k K]
    (p : J → K) (hp : p ≠ 0) :
    ∃ (H : Finset K) (a : K), a ≠ 0 ∧
      H.card + 1 ≤ finrank k (Submodule.span k (Set.range p)) ∧
      ∀ j, p j / a ∈ IntermediateField.adjoin k (H : Set K) := by
  classical
  have : Module.Finite k (Submodule.span k (Set.range p)) := by
    rw [← Fintype.range_linearCombination]
    infer_instance
  obtain ⟨t, _, hcard, heq, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn k (Set.range p)
  have hmem (j : J) : p j ∈ Submodule.span k (t : Set K) :=
    heq.symm ▸ Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨a, ha, hn⟩ : ∃ a ∈ t, a ≠ 0 := by
    by_contra! h
    have hbot : Submodule.span k (t : Set K) ≤ ⊥ :=
      Submodule.span_le.mpr (fun x hx => h x hx)
    exact hp (funext fun j => hbot (hmem j))
  let H := (t.erase a).image (fun x => x / a)
  refine ⟨H, a, hn, ?_, ?_⟩
  · exact (Nat.add_le_add_right Finset.card_image_le 1).trans_eq
      ((Finset.card_erase_add_one ha).trans hcard)
  intro j
  let F := IntermediateField.adjoin k (H : Set K)
  refine Submodule.span_induction
    (p := fun x _ => x / a ∈ F) ?_ ?_ ?_ ?_ (hmem j)
  · intro x hx
    by_cases h : x = a
    · rw [h, div_self hn]
      exact F.one_mem
    apply IntermediateField.subset_adjoin
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩, rfl⟩
  · rw [zero_div]
    exact F.zero_mem
  · intro x y _ _ hx hy
    rw [add_div]
    exact F.add_mem hx hy
  · intro c x _ hx
    rw [Algebra.smul_def, mul_div_assoc]
    exact F.mul_mem (F.algebraMap_mem c) hx

end LBInt

namespace LBInt
open Matrix
open scoped Classical
variable {k K I J : Type} [Field k] [Field K] [Algebra k K] [Fintype I]

-- The zero-row bound is preserved by scalar extension. Otherwise the indicated
-- rows would have a kernel over the extension but none over the ground field.
theorem zero_rows [Fintype J] {d : ℕ} (A : Matrix I J k)
    (hA : ∀ u : J → k, u ≠ 0 → (Finset.univ.filter
      (fun i => A.mulVec u i = 0)).card ≤ d)
    (u : J → K) (hu : u ≠ 0) (Z : Finset I)
    (hZ : ∀ i ∈ Z, (A.map (algebraMap k K)).mulVec u i = 0) : Z.card ≤ d := by
  by_contra! hd
  let M := A.submatrix (fun i : ↥Z => i.val) id
  have hi : Function.Injective M.mulVec := by
    apply (inj_mulVec_iff M).mpr
    intro v hv
    by_contra hne
    have hsub : Z ⊆ Finset.univ.filter (fun i => A.mulVec v i = 0) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hv ⟨i, hi⟩⟩
    exact hd.not_ge ((Finset.card_le_card hsub).trans (hA v hne))
  exact hu ((inj_mulVec_iff _).mp (inj_map (algebraMap k K) hi) u
    (funext fun i => hZ i.val i.property))

omit [Fintype I] in
theorem normalized_eval [Fintype J] (A : Matrix I J k) (u : J → K) (a : K)
    (F : IntermediateField k K) (hu : ∀ j, u j / a ∈ F) (i : I) :
    (A.map (algebraMap k K)).mulVec u i / a ∈ F := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_div, Matrix.map_apply, mul_div_assoc]
  exact F.sum_mem fun j _ => F.mul_mem (F.algebraMap_mem _) (hu j)

omit [Fintype I] in
theorem solve_coordinate (F : IntermediateField k K) {a b c x y z : K}
    (hz : z ≠ 0) (ha : a ≠ 0) (he : a*x + b*y + c = 0)
    (hA : a / z ∈ F) (hB : b / z ∈ F) (hC : c / z ∈ F) (hy : y ∈ F) : x ∈ F := by
  have h : a / z * x + b / z * y + c / z = 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, he, zero_div]
  have hex : x = -(b / z * y + c / z) / (a / z) := by
    rw [eq_div_iff (div_ne_zero ha hz), mul_comm x, eq_neg_iff_add_eq_zero, ← add_assoc]
    exact h
  rw [hex]
  exact F.div_mem (F.neg_mem (F.add_mem (F.mul_mem hB hy) hC)) hA

-- One free coordinate per row suffices, except on the common zero set.
theorem l_coordinates (k : Type) [Field k] [Algebra k K] (a b c x y : I → K)
    (he : a*x + b*y + c = 0)
    (H : Finset K) (z : K) (hz : z ≠ 0)
    (ha : ∀ i, a i / z ∈ IntermediateField.adjoin k (H : Set K))
    (hb : ∀ i, b i / z ∈ IntermediateField.adjoin k (H : Set K))
    (hc : ∀ i, c i / z ∈ IntermediateField.adjoin k (H : Set K))
    (S : Finset (I ⊕ I)) (hs : AlgebraicIndependent k (fun i : ↥S => Sum.elim x y i.val)) :
    S.card ≤ H.card + Fintype.card I +
      (Finset.univ.filter (fun i => a i = 0 ∧ b i = 0)).card := by
  classical
  let Z := Finset.univ.filter (fun i => a i = 0 ∧ b i = 0)
  let f := fun i => if a i = 0 then x i else y i
  let G := H ∪ Finset.univ.image f ∪ Z.image y
  let F := IntermediateField.adjoin k (G : Set K)
  have hsub : IntermediateField.adjoin k (H : Set K) ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    apply IntermediateField.subset_adjoin
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hw)))
  have hxy (i : I) : x i ∈ F ∧ y i ∈ F := by
    have hfi : f i ∈ F := by
      apply IntermediateField.subset_adjoin
      exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
    have he' : a i*x i + b i*y i + c i = 0 := congrFun he i
    by_cases h : a i = 0
    · have hxi : x i ∈ F := by simpa [f, h] using hfi
      refine ⟨hxi, ?_⟩
      by_cases h' : b i = 0
      · apply IntermediateField.subset_adjoin
        exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem y
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h, h'⟩)))
      rw [add_comm (a i * x i)] at he'
      exact solve_coordinate F hz h' he' (hsub (hb i)) (hsub (ha i)) (hsub (hc i)) hxi
    · have hyi : y i ∈ F := by simpa [f, h] using hfi
      exact ⟨solve_coordinate F hz h he' (hsub (ha i)) (hsub (hb i)) (hsub (hc i)) hyi, hyi⟩
  have hm (i : ↥S) : Sum.elim x y i.val ∈ F := by
    rcases i with ⟨i | i, _⟩
    · exact (hxy i).1
    · exact (hxy i).2
  have hcard := card_le_of_adjoin hs (H := G) hm
  rw [Fintype.card_coe] at hcard
  have hu : (Finset.univ.image f).card ≤ Fintype.card I := Finset.card_image_le
  exact hcard.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hu _))
    Finset.card_image_le))

end LBInt

namespace LBInt
open Matrix
open scoped Classical

-- Pad the restrictions of C with zero columns for the first two blocks.
-- The padded system is still surjective and annihilates the full tuple.
theorem joint_parameters {k K I U V W : Type} [Field k] [Field K] [Algebra k K]
    [Fintype U] [Fintype V] [Fintype W]
    (C : Matrix I W k) (u : U → K) (v : V → K) (t : W → K)
    (hna : ¬ (u = 0 ∧ v = 0 ∧ t = 0))
    (Z : Finset I)
    (hs : Function.Surjective (fun w : W → k => fun i : ↥Z => C.mulVec w i.val))
    (ht : ∀ i ∈ Z, (C.map (algebraMap k K)).mulVec t i = 0) :
    ∃ (H : Finset K) (z : K), z ≠ 0 ∧
      H.card + 1 + Z.card ≤ Fintype.card U + Fintype.card V + Fintype.card W ∧
      (∀ i, u i / z ∈ IntermediateField.adjoin k (H : Set K)) ∧
      (∀ i, v i / z ∈ IntermediateField.adjoin k (H : Set K)) ∧
      (∀ i, t i / z ∈ IntermediateField.adjoin k (H : Set K)) := by
  classical
  let M : Matrix (↥Z) (U ⊕ V ⊕ W) k :=
    Matrix.of fun i => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (C i.val))
  let p := Sum.elim u (Sum.elim v t)
  have hp : p ≠ 0 := by
    intro h
    exact hna ⟨funext fun j => congrFun h (.inl j),
      funext fun j => congrFun h (.inr (.inl j)),
      funext fun j => congrFun h (.inr (.inr j))⟩
  have hM : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨w, rfl⟩ := hs y
    refine ⟨Sum.elim 0 (Sum.elim 0 w), ?_⟩
    funext i
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hz : (M.map (algebraMap k K)).mulVec p = 0 := by
    funext i
    simpa [M, p, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using ht i.val i.property
  have hr := parameter_rank M hM p hz
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_sum, ← add_assoc] at hr
  obtain ⟨H, z, hnz, hc, hq⟩ := normalize_parameters k p hp
  exact ⟨H, z, hnz, (Nat.add_le_add_right hc _).trans hr,
    fun i => hq (.inl i), fun i => hq (.inr (.inl i)), fun i => hq (.inr (.inr i))⟩

theorem l_dimension {k K I U V W : Type} [Field k] [Field K] [Algebra k K]
    [Fintype I] [Fintype U] [Fintype V] [Fintype W] {w : ℕ}
    (A : Matrix I U k) (B : Matrix I V k) (C : Matrix I W k)
    (hA : ∀ u : U → k, u ≠ 0 → (Finset.univ.filter
      (fun i => A.mulVec u i = 0)).card ≤ 18 * w)
    (hB : ∀ v : V → k, v ≠ 0 → (Finset.univ.filter
      (fun i => B.mulVec v i = 0)).card ≤ 14 * w)
    (hC : Function.Injective C.mulVec)
    (hs : ∀ Z : Finset I, Z.card ≤ 18 * w →
      Function.Surjective (fun w : W → k => fun i : ↥Z => C.mulVec w i.val))
    (x y : I → K) (u : U → K) (v : V → K) (t : W → K)
    (hna : ¬ (u = 0 ∧ v = 0 ∧ t = 0))
    (he : (A.map (algebraMap k K)).mulVec u * x +
      (B.map (algebraMap k K)).mulVec v * y + (C.map (algebraMap k K)).mulVec t = 0)
    (S : Finset (I ⊕ I)) (hS : AlgebraicIndependent k (fun i : ↥S => Sum.elim x y i.val)) :
    S.card + 1 ≤ Fintype.card I +
      (Fintype.card U + Fintype.card V + Fintype.card W) := by
  let a := (A.map (algebraMap k K)).mulVec u
  let b := (B.map (algebraMap k K)).mulVec v
  let c := (C.map (algebraMap k K)).mulVec t
  let Z := Finset.univ.filter (fun i => a i = 0 ∧ b i = 0)
  have hZ : Z.card ≤ 18 * w := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        have ht : (C.map (algebraMap k K)).mulVec t = 0 := by
          simpa [hu, hv] using he
        exact hna ⟨hu, hv, (inj_mulVec_iff _).mp (inj_map _ hC) t ht⟩
      exact (zero_rows B hB v hv Z (fun _ hi => (Finset.mem_filter.mp hi).2.2)).trans
        (by omega)
    · exact zero_rows A hA u hu Z (fun _ hi => (Finset.mem_filter.mp hi).2.1)
  have ht (i : I) (hi : i ∈ Z) : c i = 0 := by
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hi).2
    have h : a i * x i + b i * y i + c i = 0 := congrFun he i
    simpa [ha, hb] using h
  obtain ⟨H, z, hn, hr, hu, hv, ht'⟩ := joint_parameters C u v t hna Z (hs Z hZ) ht
  have hc : S.card ≤ H.card + Fintype.card I + Z.card :=
    l_coordinates k a b c x y he H z hn (normalized_eval A u z _ hu)
      (normalized_eval B v z _ hv) (normalized_eval C t z _ ht') S hS
  omega

end LBInt

namespace LBInt
open MvPolynomial

lemma cubeFree {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I]
    (f : I → K) (hf : AlgebraicIndependent k f) :
    LinearIndependent k (fun i => f i ^ 3) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have eq : (∑ j, C (a j) * (X j : MvPolynomial I k) ^ 3) = 0 := by
    apply (show Function.Injective (aeval f : MvPolynomial I k →ₐ[k] K) from hf)
    simpa [Algebra.smul_def] using ha
  let v : I → k := fun j => if i = j then 1 else 0
  have hv := congrArg (aeval v : MvPolynomial I k →ₐ[k] k) eq
  simpa [v,ite_pow] using hv

lemma cubeDimension {k K : Type} [Field k] [Field K] [Algebra k K]
    {m n : ℕ} (J J' : Matrix (Fin m) (Fin n) k) (b d : k) (c c' : Fin m → k)
    (hb : b ≠ 0) (hd : d ≠ 0) (hc : ∀ i, c' i ≠ 0)
    (x y : Fin m → K) (h : Fin n → K) (hh : ∀ i : Fin m,
      (J.map (algebraMap k K)).mulVec h i + algebraMap k K b * y i ^ 3 +
        algebraMap k K d * algebraMap k K (c i) * x i ^ 3 = 0 ∧
      (J'.map (algebraMap k K)).mulVec h i + algebraMap k K d * x i ^ 3 *
        algebraMap k K (c' i) = 0)
    (S : Finset (Fin m ⊕ Fin m)) (hs : AlgebraicIndependent k
      (fun i : ↥S => Sum.elim x y i.val)) : S.card ≤ n := by
  classical
  let W : Submodule k K := Submodule.span k (Set.range h)
  have mv (M : Matrix (Fin m) (Fin n) k) (i : Fin m) :
      (M.map (algebraMap k K)).mulVec h i ∈ W := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    apply W.sum_mem
    intro j _
    simpa [Algebra.smul_def] using
      W.smul_mem (M i j) (show h j ∈ W from Submodule.subset_span (Set.mem_range_self _))
  have hx (i : Fin m) : x i ^ 3 ∈ W := by
    apply (W.smul_mem_iff (mul_ne_zero hd (hc i))).mp
    have eq : (d * c' i) • x i ^ 3 = -(J'.map (algebraMap k K)).mulVec h i := by
      rw [Algebra.smul_def, map_mul, mul_right_comm]
      exact eq_neg_of_add_eq_zero_right (hh i).2
    rw [eq]
    exact W.neg_mem (mv J' i)
  have hy (i : Fin m) : y i ^ 3 ∈ W := by
    apply (W.smul_mem_iff hb).mp
    have eq : b • y i ^ 3 = -(J.map (algebraMap k K)).mulVec h i - (d * c i) • x i ^ 3 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      linear_combination (hh i).1
    rw [eq]
    exact W.sub_mem (W.neg_mem (mv J i)) (W.smul_mem _ (hx i))
  have all (j : Fin m ⊕ Fin m) : (Sum.elim x y j) ^ 3 ∈ W := by
    cases j with
    | inl i => exact hx i
    | inr i => exact hy i
  let _ : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range h)
  have hi := (cubeFree _ hs).codRestrict W (fun i => all i.val)
  have hr : Module.finrank k W ≤ Fintype.card (Fin n) := finrank_range_le_card h
  simpa using hi.fintype_card_le_finrank.trans hr

lemma recoverMatrix {k : Type} [Field k] {m n : ℕ} (J : Matrix (Fin m) (Fin n) k)
    (hj : Function.Injective J.mulVec) : ∃ W : Matrix (Fin n) (Fin m) k, W * J = 1 := by
  obtain ⟨f,hf⟩ := J.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨LinearMap.toMatrix' f, Matrix.mulVec_injective ?_⟩
  ext v i
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, LinearMap.toMatrix'_mulVec]
  exact congrFun (LinearMap.congr_fun hf v) i


lemma evalMV {k K σ : Type} [Field k] [Field K] [Algebra k K]
    {m n : ℕ} (v : σ → K) (M : Matrix (Fin m) (Fin n) k)
    (u : Fin n → MvPolynomial σ k) (i : Fin m) :
    aeval v ((M.map C).mulVec u i) =
      (M.map (algebraMap k K)).mulVec (fun j => aeval v (u j)) i := by
  simp [Matrix.mulVec, dotProduct]

theorem t_bound {k : Type} [Field k] [IsAlgClosed k] [CharP k 3]
    {m n : ℕ} (J J' : Matrix (Fin m) (Fin n) k)
    (b d : k) (c c' : Fin m → k)
    (hb : b ≠ 0) (hd : d ≠ 0) (hc : ∀ i, c' i ≠ 0)
    (hJ : Function.Injective J.mulVec) :
    ∃ G : Finset (MvPolynomial (Fin m ⊕ Fin m) k),
      ∀ (K : Type) [Field K] [Algebra k K] (x y : Fin m → K),
        let ι := algebraMap k K
        let X := Sum.elim x y
        let T := ∃ h : Fin n → K, ∀ i : Fin m,
          (J.map ι).mulVec h i + ι b * y i ^ 3 + ι d * ι (c i) * x i ^ 3 = 0 ∧
          (J'.map ι).mulVec h i + ι d * x i ^ 3 * ι (c' i) = 0
        (T ↔ ∀ f ∈ G, MvPolynomial.aeval X f = 0) ∧
        (∀ S : Finset (Fin m ⊕ Fin m), (AlgebraicIndependent k (fun i : ↥S => X i.val) →
          T → S.card ≤ n)) := by
  classical
  obtain ⟨W,hW⟩ := recoverMatrix J hJ
  let P := MvPolynomial (Fin m ⊕ Fin m) k
  let rhs : Fin m → P := fun i =>
    -(C b * X (Sum.inr i) ^ 3 + C d * C (c i) * X (Sum.inl i) ^ 3)
  let lift : Fin n → P := (W.map C).mulVec rhs
  let eq1 : Fin m → P := fun i => (J.map C).mulVec lift i +
    C b * X (Sum.inr i) ^ 3 + C d * C (c i) * X (Sum.inl i) ^ 3
  let eq2 : Fin m → P := fun i => (J'.map C).mulVec lift i +
    C d * X (Sum.inl i) ^ 3 * C (c' i)
  refine ⟨Finset.univ.image eq1 ∪ Finset.univ.image eq2, ?_⟩
  intro K _ _ x y ι Xv T
  let a : Fin n → K := fun j => aeval Xv (lift j)
  have e1 (i : Fin m) : aeval Xv (eq1 i) =
      (J.map ι).mulVec a i + ι b * y i ^ 3 + ι d * ι (c i) * x i ^ 3 := by
    simp only [eq1, map_add, evalMV, map_mul, map_pow, aeval_C, aeval_X]
    rfl
  have e2 (i : Fin m) : aeval Xv (eq2 i) =
      (J'.map ι).mulVec a i + ι d * x i ^ 3 * ι (c' i) := by
    simp only [eq2, map_add, evalMV, map_mul, map_pow, aeval_C, aeval_X]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨h,hh⟩
    have inv : a = h := by
      have rh : (fun i => aeval Xv (rhs i)) = (J.map ι).mulVec h := by
        funext i
        simp only [rhs, map_neg, map_add, map_mul, map_pow, aeval_C, aeval_X]
        change -(ι b * y i ^ 3 + ι d * ι (c i) * x i ^ 3) = _
        linear_combination -(hh i).1
      have eq : (W.map ι) * (J.map ι) = 1 := by
        change W.map (algebraMap k K) * J.map (algebraMap k K) = _
        rw [← Matrix.map_mul, hW, Matrix.map_one _ (map_zero _) (map_one _)]
      funext j
      change aeval Xv ((W.map C).mulVec rhs j) = _
      rw [evalMV, rh]
      change (W.map ι).mulVec ((J.map ι).mulVec h) j = _
      rw [Matrix.mulVec_mulVec, eq, Matrix.one_mulVec]
    intro f hf
    rcases Finset.mem_union.mp hf with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      rw [e1, inv]
      exact (hh i).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      rw [e2, inv]
      exact (hh i).2
  · intro h
    refine ⟨a, fun i => ?_⟩
    rw [← e1, ← e2]
    exact ⟨h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  · rintro S hs ⟨h,hh⟩
    exact cubeDimension J J' b d c c' hb hd hc x y h hh S hs

end LBInt

theorem Conjectures.LanglandsBridges.CriticalInterpolationExceptionalDimension : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (g m : ℕ),
      1 < g →
      let w := 2 * (g - 1)
      30 * w < m →
      let D := fun a : ℕ => Fin ((2 * a - 1) * (g - 1))
      let V := Fin m
      ∀ (A : Matrix V (D 18) k) (B : Matrix V (D 14) k)
        (C : Matrix V (D 24) k) (J J' : Matrix V (D 30) k)
        (b d : k) (c c' : V → k),
        b ≠ 0 → d ≠ 0 → (∀ i, c' i ≠ 0) →
        (∀ u : D 18 → k, (u ≠ 0 → (Finset.univ.filter
          (fun i => A.mulVec u i = 0)).card ≤ 18 * w)) →
        (∀ v : D 14 → k, (v ≠ 0 → (Finset.univ.filter
          (fun i => B.mulVec v i = 0)).card ≤ 14 * w)) →
        Function.Injective C.mulVec → Function.Injective J.mulVec →
        (∀ S : Finset V, (S.card ≤ 18 * w →
          Function.Surjective (fun u : D 24 → k => fun i : ↥S => C.mulVec u i.val))) →
        let P := MvPolynomial (V ⊕ V) k
        ∃ F G : Finset P,
          ∀ (K : Type) [Field K] [Algebra k K] (x y : V → K),
            let ι := algebraMap k K
            let X := Sum.elim x y
            let L := ∃ (u : D 18 → K) (v : D 14 → K) (t : D 24 → K),
              ¬ (u = 0 ∧ v = 0 ∧ t = 0) ∧
              (A.map ι).mulVec u * x + (B.map ι).mulVec v * y + (C.map ι).mulVec t = 0
            let T := ∃ h : D 30 → K, ∀ i : V,
              (J.map ι).mulVec h i + ι b * y i ^ 3 + ι d * ι (c i) * x i ^ 3 = 0 ∧
              (J'.map ι).mulVec h i + ι d * x i ^ 3 * ι (c' i) = 0
            (L ↔ ∀ f ∈ F, MvPolynomial.aeval X f = 0) ∧
            (T ↔ ∀ f ∈ G, MvPolynomial.aeval X f = 0) ∧
            (∀ S : Finset (V ⊕ V), (AlgebraicIndependent k (fun i : ↥S => X i.val) →
              ((L ∨ T) → S.card ≤ m + 109 * (g - 1) - 1) ∧
              (T → S.card ≤ 59 * (g - 1))))) := by
  classical
  intro k _ _ _ g m hg w hm D V A B C J J' b d c c' hb hd hc hA hB hC hJ hs P
  obtain ⟨F, hF⟩ := LBInt.l_closed A B C
  obtain ⟨G, hG⟩ := LBInt.t_bound J J' b d c c' hb hd hc hJ
  refine ⟨F, G, ?_⟩
  intro K _ _ x y ι X L T
  obtain ⟨hGe, hGd⟩ := hG K x y
  refine ⟨hF K x y, hGe, ?_⟩
  intro S hS
  have hT : T → S.card ≤ 59 * (g - 1) := hGd S hS
  refine ⟨?_, hT⟩
  rintro (h | h)
  · obtain ⟨u, v, t, hna, he⟩ := h
    have hr := LBInt.l_dimension A B C hA hB hC hs x y u v t hna he S hS
    simp only [V, D, Fintype.card_fin] at hr
    omega
  · have := hT h
    omega
