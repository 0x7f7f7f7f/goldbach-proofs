import Mathlib

namespace RayComp

section
variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}

private theorem tri (A B : (Matrix (Fin a) (Fin a) F)ˣ) (w z : Fin a → ℤ)
    (h : ∀ k : ℤ, Submodule.span F {v | ∃ i, k ≤ w i ∧ v = fun l => A.val l i} =
        Submodule.span F {v | ∃ i, k ≤ z i ∧ v = fun l => B.val l i})
    (i j : Fin a) (hne : (A.inv * B.val) i j ≠ 0) : (z j : ℝ) ≤ w i := by
  suffices z j ≤ w i by exact_mod_cast this
  by_contra! hi
  have hm : (fun l => B.val l j) ∈
      Submodule.span F {v | ∃ r, z j ≤ w r ∧ v = fun l => A.val l r} := by
    rw [h]
    exact Submodule.subset_span ⟨j, le_rfl, rfl⟩
  apply hne
  change (A.inv.mulVec (fun l => B.val l j)) i = 0
  refine Submodule.span_induction (p := fun v _ => (A.inv.mulVec v) i = 0) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨r, hr, rfl⟩
    have hir : i ≠ r := fun e => (hi.trans_le hr).ne (congrArg w e)
    change (A.inv * A.val) i r = 0
    rw [A.inv_val, Matrix.one_apply_ne hir]
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
  · intro c x _ hx
    rw [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]

private theorem det_order (T : Matrix (Fin a) (Fin a) F) (w z : Fin a → ℤ)
    (ht : ∀ i j, T i j ≠ 0 → (z j : ℝ) ≤ w i)
    {k : ℕ} (u v : Fin k → Fin a)
    (hd : Matrix.det (fun i j : Fin k => T (u i) (v j)) ≠ 0) :
    (∑ i, (z (v i) : ℝ)) ≤ ∑ i, (w (u i) : ℝ) := by
  change (T.submatrix u v).det ≠ 0 at hd
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hprod := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ)
  rw [← Equiv.sum_comp σ (fun i => (w (u i) : ℝ))]
  exact Finset.sum_le_sum fun i hi => ht _ _ (hprod i hi)

private theorem bounded (T : Matrix (Fin a) (Fin a) F) :
    ∃ C : ℝ, (∀ i j, ‖T i j‖ ≤ C) ∧
      ∀ k ≤ a, ∀ u v : Fin k → Fin a, ‖Matrix.det (fun i j => T (u i) (v j))‖ ≤ C := by
  let f := fun p : Fin a × Fin a => ‖T p.1 p.2‖
  let g := fun p : Σ k : Fin (a+1), (Fin k.val → Fin a) × (Fin k.val → Fin a) =>
    ‖Matrix.det (fun i j => T (p.2.1 i) (p.2.2 j))‖
  obtain ⟨c, hc⟩ := (Set.finite_range f).bddAbove
  obtain ⟨d, hd⟩ := (Set.finite_range g).bddAbove
  refine ⟨max c d, fun i j => le_max_of_le_left ?_, fun k hk u v => le_max_of_le_right ?_⟩
  · exact hc (Set.mem_range_self (f := f) (i, j))
  · exact hd (Set.mem_range_self (f := g) ⟨⟨k, Nat.lt_succ_of_le hk⟩, u, v⟩)

private theorem weighted {p s x y C : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 ≤ s)
    (b : F) (hb : ‖b‖ ≤ C) (ho : b ≠ 0 → y ≤ x) :
    ‖b‖ * p ^ (s * (x - y)) ≤ C := by
  by_cases h : b = 0
  · simpa [h] using hb
  exact (mul_le_of_le_one_right (norm_nonneg b)
    (Real.rpow_le_one hp.le hp'.le (mul_nonneg hs (sub_nonneg.mpr (ho h))))).trans hb

private theorem vect [IsUltrametricDist F] (A B : (Matrix (Fin a) (Fin a) F)ˣ)
    (w z : Fin a → ℤ) {p C s : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (he : ∀ i l, ‖(A.inv * B.val) i l‖ * p ^ (s * ((w i : ℝ) - z l)) ≤ C)
    (v : Fin a → F) :
    ‖fun i => ‖(A.inv.mulVec v) i‖ * p ^ (s * (w i : ℝ))‖ ≤
      C * ‖fun i => ‖(B.inv.mulVec v) i‖ * p ^ (s * (z i : ℝ))‖ := by
  let t := B.inv.mulVec v
  let f := fun i => ‖t i‖ * p ^ (s * (z i : ℝ))
  have eq : A.inv.mulVec v = (A.inv * B.val).mulVec t := by
    unfold t
    rw [Matrix.mulVec_mulVec, mul_assoc, B.val_inv, mul_one]
  rw [eq]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr ?_
  intro i
  have hi := Real.rpow_pos_of_pos hp (s * (w i : ℝ))
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hi.le)]
  apply (le_div_iff₀ hi).mp
  change ‖∑ j, (A.inv * B.val) i j * t j‖ ≤ C * ‖f‖ / _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hC (norm_nonneg _)) hi.le)
  intro j _
  apply (le_div_iff₀ hi).mpr
  have hj : f j ≤ ‖f‖ := (le_abs_self _).trans (norm_le_pi_norm f j)
  calc
    _ = (‖(A.inv * B.val) i j‖ * p ^ (s * ((w i : ℝ) - z j))) * f j := by
      unfold f
      rw [norm_mul, mul_sub, Real.rpow_sub hp]
      have hjp := Real.rpow_pos_of_pos hp (s * (z j : ℝ))
      field_simp
    _ ≤ C * ‖f‖ := mul_le_mul (he i j) hj
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp.le _)) hC

end

theorem compare : (∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] (a:ℕ) (π:F),
 0<‖π‖ → ‖π‖<1 →
 let M := Matrix (Fin a) (Fin a) F
 let normAt := fun (A:Mˣ) (y:Fin a → ℝ) (v:Fin a → F) =>
   ‖fun i => ‖((↑A⁻¹:M).mulVec v) i‖*‖π‖^(y i)‖
 ∀ (A B:Mˣ) (w z:Fin a → ℤ),
 (∀ k:ℤ, Submodule.span F {v | ∃ i,k≤w i ∧ v=fun l => (A:M) l i}=
   Submodule.span F {v | ∃ i,k≤z i ∧ v=fun l => (B:M) l i}) →
 ∃ C:ℝ, 1≤C ∧
 (∀ s:ℝ, 0≤ s →
   (∀ i l, ‖((↑A⁻¹:M)*(B:M)) i l‖*‖π‖^(s*((w i:ℝ)-z l))≤C ∧
     ‖((↑B⁻¹:M)*(A:M)) i l‖*‖π‖^(s*((z i:ℝ)-w l))≤C) ∧
   (∀ k:ℕ, k≤a → ∀ u v:Fin k → Fin a, Function.Injective u → Function.Injective v →
     ‖Matrix.det (fun i j:Fin k => ((↑A⁻¹:M)*(B:M)) (u i) (v j))‖*
       ‖π‖^(s*((∑ i,(w (u i):ℝ))-(∑ j,(z (v j):ℝ))))≤C ∧
     ‖Matrix.det (fun i j:Fin k => ((↑B⁻¹:M)*(A:M)) (u i) (v j))‖*
       ‖π‖^(s*((∑ i,(z (u i):ℝ))-(∑ j,(w (v j):ℝ))))≤C) ∧
   ∀ v:Fin a → F,
     normAt A (fun i => s*(w i:ℝ)) v≤C*normAt B (fun i => s*(z i:ℝ)) v ∧
     normAt B (fun i => s*(z i:ℝ)) v≤C*normAt A (fun i => s*(w i:ℝ)) v) ∧
 ∀ (X:Type*) [MetricSpace X] (P:Mˣ → (Fin a → ℝ) → X) (κ:ℝ), 0<κ →
 (∀ (D E:Mˣ) (x y:Fin a → ℝ) (c:ℝ), 1≤c →
   (∀ v, normAt D x v≤c*normAt E y v ∧ normAt E y v≤c*normAt D x v) →
   dist (P D x) (P E y)≤κ*Real.log c) →
 ∃ D:ℝ, ∀ s:ℝ, 0≤ s →
   dist (P A (fun i => s*(w i:ℝ))) (P B (fun i => s*(z i:ℝ)))≤D) := by
  intro F _ _ a π hp hp' M normAt A B w z h
  have ht := tri A B w z h
  have ht' := tri B A z w (fun k => (h k).symm)
  obtain ⟨c, hc, fc⟩ := bounded (A.inv * B.val)
  obtain ⟨d, hd, fd⟩ := bounded (B.inv * A.val)
  let C := max 1 (max c d)
  have h1 : 1 ≤ C := le_max_left _ _
  have h0 : 0 ≤ C := zero_le_one.trans h1
  have hcl : c ≤ C := le_max_of_le_right (le_max_left _ _)
  have hdl : d ≤ C := le_max_of_le_right (le_max_right _ _)
  have e (s : ℝ) (hs : 0 ≤ s) (i l : Fin a) :
      ‖(A.inv * B.val) i l‖ * ‖π‖ ^ (s * ((w i : ℝ) - z l)) ≤ C :=
    weighted hp hp' hs _ ((hc i l).trans hcl) (ht i l)
  have e' (s : ℝ) (hs : 0 ≤ s) (i l : Fin a) :
      ‖(B.inv * A.val) i l‖ * ‖π‖ ^ (s * ((z i : ℝ) - w l)) ≤ C :=
    weighted hp hp' hs _ ((hd i l).trans hdl) (ht' i l)
  have hv (s : ℝ) (hs : 0 ≤ s) (v : Fin a → F) :=
    And.intro (vect A B w z hp h0 (e s hs) v) (vect B A z w hp h0 (e' s hs) v)
  refine ⟨C, h1, ?_, ?_⟩
  · intro s hs
    refine ⟨fun i l => ⟨e s hs i l, e' s hs i l⟩, ?_, hv s hs⟩
    intro k hk u v _ _
    exact ⟨weighted hp hp' hs _ ((fc k hk u v).trans hcl) (det_order _ w z ht u v),
      weighted hp hp' hs _ ((fd k hk u v).trans hdl) (det_order _ z w ht' u v)⟩
  · intro X _ P κ _ hP
    exact ⟨κ * Real.log C, fun s hs => hP A B _ _ C h1 (hv s hs)⟩

end RayComp
