import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Coordinate

noncomputable section
open scoped Classical
namespace MCV

variable {E : Type} [Field E]

private theorem span_smul_le (c d : Cub E) (m n : ℕ) (left right : Prop) (u v : E) :
    spanDisjoint (u • c) (v • d) m n left right ≤ spanDisjoint c d m n left right := by
  apply Submodule.span_le.mpr
  rintro g ⟨r, s, t, U, V, hl, hr, hg⟩
  let f : Ten E m n := fun x y =>
    (∏ j : Fin r, c (fun i => x (U (Sum.inl (j,i))))) *
    (∏ j : Fin s, d (fun i => y (V (Sum.inl (j,i))))) *
    (∏ j : Fin t, if x (U (Sum.inr j)) = y (V (Sum.inr j)) then (1 : E) else 0)
  have hf : f ∈ spanDisjoint c d m n left right :=
    Submodule.subset_span ⟨r, s, t, U, V, hl, hr, fun _ _ => rfl⟩
  have he : g = (u ^ r * v ^ s) • f := by
    funext x y
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, f, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [he]
  exact Submodule.smul_mem _ _ hf

theorem spanDisjoint_smul (c d : Cub E) (m n : ℕ) (left right : Prop)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    spanDisjoint (u • c) (v • d) m n left right = spanDisjoint c d m n left right := by
  apply le_antisymm (span_smul_le c d m n left right u v)
  simpa only [inv_smul_smul₀ hu, inv_smul_smul₀ hv] using
    span_smul_le (u • c) (v • d) m n left right u⁻¹ v⁻¹

variable [CharZero E] {a b k l : ℕ}

private theorem qTen_span (E : Type) [Field E] [CharZero E] {c d : Cub ℚ}
    {left right : Prop} {G : Ten ℚ a b} (hG : G ∈ spanDisjoint c d a b left right) :
    qTen E G ∈ spanDisjoint (qCub E c) (qCub E d) a b left right := by
  unfold spanDisjoint at hG
  induction hG using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, s, t, U, V, hl, hr, hf⟩ := hf
    refine Submodule.subset_span ⟨r, s, t, U, V, hl, hr, ?_⟩
    intro x y
    simp only [qTen, hf, map_mul, map_prod, qCub, apply_ite, map_one, map_zero]
  | zero =>
    have he : qTen E (0 : Ten ℚ a b) = 0 := by
      funext x y
      simp [qTen]
    rw [he]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have he : qTen E (f + g) = qTen E f + qTen E g := by
      funext x y
      simp [qTen]
    rw [he]
    exact Submodule.add_mem _ hf hg
  | smul u f _ hf =>
    have he : qTen E (u • f) = algebraMap ℚ E u • qTen E f := by
      funext x y
      simp only [qTen, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [he]
    exact Submodule.smul_mem _ _ hf

private theorem alt_cast (E : Type) [Field E] [CharZero E] (z : Word 27) :
    algebraMap ℚ E (alt ℚ z) = alt E z := by
  unfold alt
  rw [RingHom.map_det]
  congr 1
  ext i j
  change algebraMap ℚ E (if z i = j then 1 else 0) = (if z i = j then 1 else 0)
  split <;> simp

private theorem op_coord (φ : E →ₗ[ℚ] ℚ) (w : Weights) (i : J) (s : ℤ) (r t : I) (z : E) :
    φ (op E w i s r t * z) = op ℚ w i s r t * φ z := by
  simp only [op, Matrix.of_apply]
  split <;> simp

private theorem inv_coord (φ : E →ₗ[ℚ] ℚ) {w : Weights}
    {F : Ten E a b} (hF : Inv w F) : Inv w (fun x y => φ (F x y)) := by
  intro i s hs x y
  simpa only [map_sum, op_coord] using congrArg φ (hF i s hs x y)

-- A common finite set of basis indices suffices for all entries of a tensor.
private theorem basis_sum_on {ι : Type} (B : Module.Basis ι ℚ E)
    (z : E) (S : Finset ι) (hS : (B.repr z).support ⊆ S) :
    ∑ i ∈ S, B i * algebraMap ℚ E (B.coord i z) = z := by
  rw [← Finset.sum_subset hS]
  · calc
      _ = ∑ i ∈ (B.repr z).support, B.repr z i • B i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
      _ = z := B.linearCombination_repr z
  · intro i _ hi
    rw [Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hi, map_zero, mul_zero]

section Padding

variable (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
  (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27))

private theorem qTen_pad (E : Type) [Field E] [CharZero E] (F : Ten ℚ a b) :
    qTen E (padded F k l p q 1 1) = padded (qTen E F) k l p q 1 1 := by
  funext u v
  simp only [qTen, padded, map_mul, map_prod, map_one, alt_cast]

omit [CharZero E] in
private theorem pad_smul (F : Ten E a b) (x y : E) :
    padded F k l p q x y = (x ^ k * y ^ l) • padded F k l p q 1 1 := by
  funext u v
  simp only [padded, Pi.smul_apply, smul_eq_mul, one_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem pad_basis_sum (F : Ten E a b) {ι : Type} (B : Module.Basis ι ℚ E)
    (S : Finset ι) (hS : ∀ u v, (B.repr (F u v)).support ⊆ S) :
    padded F k l p q 1 1 =
      ∑ i ∈ S, B i • padded (qTen E (fun u v => B.coord i (F u v))) k l p q 1 1 := by
  funext u v
  simp only [padded, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qTen,
    ← mul_assoc, ← Finset.sum_mul]
  rw [basis_sum_on B _ S (hS _ _)]

end Padding

theorem padded_baseChange (E : Type) [Field E] [CharZero E] (c : Cub ℚ) {a b k l : ℕ}
    (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27))
    (h : ∀ F : Ten ℚ a b, Inv wt F →
      padded F k l p q 1 1 ∈ spanDisjoint c c (a+k*27) (b+l*27) (0 < k) (0 < l))
    (F : Ten E a b) (hF : Inv wt F) (x y : E) :
    padded F k l p q x y ∈
      spanDisjoint (qCub E c) (qCub E c) (a+k*27) (b+l*27) (0 < k) (0 < l) := by
  let B := Module.Free.chooseBasis ℚ E
  let S := Finset.univ.biUnion fun u => Finset.univ.biUnion fun v => (B.repr (F u v)).support
  have hS : ∀ u v, (B.repr (F u v)).support ⊆ S := by
    intro u v i hi
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hi⟩⟩
  rw [pad_smul, pad_basis_sum p q F B S hS]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [← qTen_pad]
  exact qTen_span E (h _ (inv_coord (B.coord i) hF))

end MCV
