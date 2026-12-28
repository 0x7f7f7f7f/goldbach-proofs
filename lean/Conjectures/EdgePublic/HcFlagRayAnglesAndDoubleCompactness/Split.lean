import Mathlib

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
open Finset
open scoped Classical
noncomputable section
namespace RayJFlag
variable {F : Type*} [Field F] {a : ℕ}

def flagSpan (f : Fin a → Fin a → F) (w : Fin a → ℤ) (k : ℤ) :=
  Submodule.span F {v | ∃ i, k ≤ w i ∧ v = f i}

private theorem col_mem (f : Fin a → Fin a → F) (w : Fin a → ℤ) (k : ℤ) (i : Fin a)
    (h : k ≤ w i) : f i ∈ flagSpan f w k := Submodule.subset_span ⟨i,h,rfl⟩

private theorem flag_le {f : Fin a → Fin a → F} {w : Fin a → ℤ} {k : ℤ}
    {P : Submodule F (Fin a → F)} (h : ∀ i, k ≤ w i → f i ∈ P) : flagSpan f w k ≤ P := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,hi,rfl⟩
  exact h i hi

private theorem flag_total {f : Fin a → Fin a → F} (w : Fin a → ℤ)
    (b : Module.Basis (Fin a) F (Fin a → F))
    (hb : ∀ k, flagSpan b w k = flagSpan f w k) :
    ⊤ ≤ Submodule.span F (Set.range f) := by
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e := col_mem (⇑b) w (w i) i le_rfl
  rw [hb] at e
  exact (flag_le fun j _ => Submodule.subset_span (Set.mem_range_self j)) e

private theorem pivot (w l : Fin a → ℤ) (b : Module.Basis (Fin a) F (Fin a → F))
    (s : Finset (Fin a)) (f : Fin a → Fin a → F) (q : Fin a → Fin a)
    (hb : ∀ k, flagSpan b w k = flagSpan f w k)
    (hp : ∀ i ∉ s, f i (q i) ≠ 0 ∧ ∀ j, f i j ≠ 0 → l (q i) ≤ l j)
    (hi : ∀ i ∉ s, ∀ j ∉ s, q i = q j → i = j)
    (hz : ∀ i ∈ s, ∀ j ∉ s, f i (q j) = 0) :
    ∃ (g : Fin a → Fin a → F) (p : Equiv.Perm (Fin a)),
      (∀ k, flagSpan b w k = flagSpan g w k) ∧ ∀ i j, g i j ≠ 0 → l (p i) ≤ l j := by
  induction s using Finset.strongInductionOn generalizing f q with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      have inj : Function.Injective q := fun i j => hi i (notMem_empty _) j (notMem_empty _)
      exact ⟨f,Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj),hb,
        fun i => (hp i (notMem_empty _)).2⟩
    obtain ⟨i,hsi,hw⟩ := exists_max_image s w h
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank
      (flag_total w b hb) (by simp)
    have hs : (univ.filter fun j => f i j ≠ 0).Nonempty := by
      by_contra! h0
      apply hli.ne_zero i
      ext j
      by_contra hj
      exact notMem_empty j (h0 ▸ mem_filter.mpr ⟨mem_univ _,hj⟩)
    obtain ⟨j,hj,hmin⟩ := exists_min_image _ l hs
    have hne := (mem_filter.mp hj).2
    have hnew (t) (ht : t ∉ s) : j ≠ q t := fun e => hne (e.symm ▸ hz i hsi t ht)
    let g := fun r => if r ∈ s.erase i then f r - (f r j / f i j) • f i else f r
    let p := fun r => if r = i then j else q r
    have gi : g i = f i := by simp [g]
    have hg (k) : flagSpan b w k = flagSpan g w k := by
      rw [hb]
      apply le_antisymm
      · apply flag_le
        intro t ht
        have hm := col_mem g w k t ht
        by_cases hti : t ∈ s.erase i
        · have hi' := col_mem g w k i (ht.trans (hw t (mem_erase.mp hti).2))
          rw [gi] at hi'
          rw [show g t = _ from ite_eq_left hti] at hm
          simpa using (flagSpan g w k).add_mem hm ((flagSpan g w k).smul_mem (f t j / f i j) hi')
        · simpa only [g,ite_eq_right hti] using hm
      · apply flag_le
        intro t ht
        unfold g
        split
        · next hti =>
            exact (flagSpan f w k).sub_mem (col_mem _ _ _ _ ht)
              ((flagSpan f w k).smul_mem _ (col_mem _ _ _ _ (ht.trans (hw t (mem_erase.mp hti).2))))
        · exact col_mem _ _ _ _ ht
    have out (t) (ht : t ∉ s.erase i) : t = i ∨ t ∉ s := by
      simpa [mem_erase,or_iff_not_imp_left] using ht
    apply ih (s.erase i) (erase_ssubset hsi) g p hg
    · intro t ht
      rcases out t ht with rfl|hs'
      · simpa [g,p] using And.intro hne
          (show ∀ r, f t r ≠ 0 → l j ≤ l r from fun r hr => hmin r (mem_filter.mpr ⟨mem_univ _,hr⟩))
      · have hti : t ≠ i := by rintro rfl; contradiction
        simpa [g,hs',p,hti] using hp t hs'
    · intro t ht u hu he
      rcases out t ht with rfl|hts
      · by_contra htu
        have hus := (out u hu).resolve_left (Ne.symm htu)
        exact hnew u hus (by simpa [p,Ne.symm htu] using he)
      have hti : t ≠ i := by rintro rfl; contradiction
      rcases out u hu with rfl|hus
      · exact (hnew t hts (by simpa [p,hti] using he.symm)).elim
      have hui : u ≠ i := by rintro rfl; contradiction
      exact hi t hts u hus (by simpa [p,hti,hui] using he)
    · intro t ht u hu
      rw [show g t = _ from ite_eq_left ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases out u hu with rfl|hus
      · simp [p, div_mul_cancel₀ _ hne]
      · have hui : u ≠ i := by rintro rfl; contradiction
        simp [p,hui,hz t (mem_erase.mp ht).2 u hus,hz i hsi u hus]

private theorem rank_flag {f : Fin a → Fin a → F} (hi : LinearIndependent F f)
    (w : Fin a → ℤ) (k : ℤ) :
    Module.finrank F (flagSpan f w k) = Fintype.card {i // k ≤ w i} := by
  let g : {i // k ≤ w i} → Fin a → F := fun i => f i.val
  have he : flagSpan f w k = Submodule.span F (Set.range g) := by
    apply le_antisymm
    · exact flag_le fun i hi' => Submodule.subset_span ⟨⟨i,hi'⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi'⟩,rfl⟩
      exact col_mem _ _ _ _ hi'
  rw [he]
  exact finrank_span_eq_card (hi.comp ((↑) : {i // k ≤ w i} → Fin a) Subtype.val_injective)

private theorem std_mem {v : Fin a → F} {w : Fin a → ℤ} {k : ℤ}
    (hv : ∀ j, v j ≠ 0 → k ≤ w j) : v ∈ flagSpan (⇑(Pi.basisFun F _)) w k := by
  rw [← (Pi.basisFun F (Fin a)).sum_repr v]
  apply Submodule.sum_mem
  intro j _
  rw [Pi.basisFun_repr]
  by_cases hj : v j = 0
  · simp [hj]
  exact (flagSpan _ w k).smul_mem _ (col_mem _ _ _ _ (hv j hj))

theorem split_bases (b : Module.Basis (Fin a) F (Fin a → F)) (w : Fin a → ℤ)
    (lam : ℕ → Fin a → ℤ) (hl : ∀ j i r, lam j i ≤ lam j r ↔ lam 0 i ≤ lam 0 r) :
    ∃ (C : (Matrix (Fin a) (Fin a) F)ˣ) (q : Equiv.Perm (Fin a)),
      (∀ k, flagSpan b w k = flagSpan (fun i j => C.val j i) w k) ∧
      ∀ j k, flagSpan (⇑(Pi.basisFun F _)) (lam j) k =
        flagSpan (fun i r => C.val r i) (fun i => lam j (q i)) k := by
  obtain ⟨g,q,hb,hq⟩ := pivot w (lam 0) b univ b id (fun _ => rfl)
    (by simp) (by simp) (by simp)
  have ht := flag_total w b hb
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank ht (by simp)
  let b' := Module.Basis.mk hi ht
  let M : Matrix (Fin a) (Fin a) F := (Pi.basisFun F _).toMatrix b'
  have hu : IsUnit M := by
    let _ : Invertible M := Module.Basis.invertibleToMatrix _ _
    exact isUnit_of_invertible M
  obtain ⟨C,hC⟩ := hu
  have hg : (fun i j => C.val j i) = g := by
    funext i j
    rw [show C.val = M from hC, show M = (Pi.basisFun F _).toMatrix b' from rfl, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    simp only [b', Module.Basis.coe_mk]
  refine ⟨C,q,?_⟩
  rw [hg]
  refine ⟨hb,fun j k => ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply flag_le
    intro i hki
    exact std_mem fun r hr => hki.trans ((hl j (q i) r).mpr (hq i r hr))
  rw [rank_flag hi, rank_flag (Pi.basisFun F (Fin a)).linearIndependent]
  exact le_of_eq (Fintype.card_congr (q.subtypeEquiv (fun _ => Iff.rfl))).symm

open Matrix in
theorem raise_weight (C : (Matrix (Fin a) (Fin a) F)ˣ)
    (t l : Fin a → ℤ) (E : Matrix (Fin a) (Fin a) F) (δ : ℤ)
    (hs : ∀ k, flagSpan (⇑(Pi.basisFun F _)) l k = flagSpan (fun i j => C.val j i) t k)
    (hE : ∀ i j, E i j ≠ 0 → δ ≤ l i - l j) :
    ∀ i j, ((C⁻¹).val * E * C.val) i j ≠ 0 → δ ≤ t i - t j := by
  intro i j hij
  let P := flagSpan (⇑(Pi.basisFun F _)) l (δ + t j)
  have hcol : C.val.col j ∈ flagSpan (⇑(Pi.basisFun F _)) l (t j) := by
    rw [hs]
    exact col_mem _ _ _ j le_rfl
  have hmem : E *ᵥ C.val.col j ∈ P := by
    have hp : flagSpan (⇑(Pi.basisFun F _)) l (t j) ≤ P.comap E.mulVecLin := by
      apply flag_le
      intro u hu
      change E *ᵥ (Pi.basisFun F _) u ∈ P
      rw [Pi.basisFun_apply, mulVec_single_one]
      apply std_mem
      intro z hz
      exact le_trans (add_le_add_right hu δ) (le_sub_iff_add_le.mp (hE z u hz))
    exact hp hcol
  by_contra! h
  let f : (Fin a → F) →ₗ[F] F := (LinearMap.proj i).comp ((C⁻¹).val.mulVecLin)
  have hk : P ≤ LinearMap.ker f := by
    unfold P
    rw [hs]
    apply flag_le
    intro r hr
    have hri : i ≠ r := by rintro rfl; omega
    change ((C⁻¹).val *ᵥ C.val.col r) i = 0
    rw [← mulVec_single_one, mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_eq_of_ne hri]
  apply hij
  have hz := hk hmem
  change ((C⁻¹).val *ᵥ E *ᵥ C.val.col j) i = 0 at hz
  rw [← mulVec_single_one, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, col_apply] at hz
  exact hz
end RayJFlag
