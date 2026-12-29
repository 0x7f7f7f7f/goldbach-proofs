import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Goal

noncomputable section
open scoped Classical
namespace MCV
namespace Raw

private def armSwap : Equiv.Perm J :=
  (Equiv.swap (2 : J) 4).trans (Equiv.swap 3 5)

private theorem swap_ctn : ∀ i j : J, Ctn (armSwap i) (armSwap j) = Ctn i j := by
  decide +kernel

private theorem first {w : Weights} (hw : GoodWeights w) :
    ∃ τ : Equiv.Perm J, (∀ i j, Ctn (τ i) (τ j) = Ctn i j) ∧
      ∃ r : I, ∀ j, w r (τ j) = wt 0 j := by
  obtain ⟨i, hi, r, hr⟩ := hw.2.1
  obtain ⟨τ, hτ, hiτ⟩ : ∃ τ : Equiv.Perm J,
      (∀ i j, Ctn (τ i) (τ j) = Ctn i j) ∧ τ 5 = i := by
    rcases hi with rfl | rfl
    · exact ⟨armSwap, swap_ctn, by decide +kernel⟩
    · exact ⟨Equiv.refl J, fun _ _ => rfl, rfl⟩
  refine ⟨τ, hτ, r, fun j => ?_⟩
  simp only [hr, ← hiτ, τ.injective.eq_iff]
  exact (show ∀ j : J, (if j = 5 then 1 else 0) = wt 0 j by decide +kernel) j

-- The two entries give a preceding weight and the reflecting simple root.
private def prev : I → I × J :=
  ![(0,0), (0,5), (1,4), (2,0), (3,1), (3,2), (4,2), (5,3), (6,0),
    (6,3), (8,3), (8,4), (10,2), (10,4), (11,5), (12,4), (13,5), (15,0),
    (15,5), (17,1), (17,5), (19,5), (20,4), (21,4), (23,0), (24,2), (25,3)]

private theorem prev_spec : ∀ i : I, i ≠ 0 → (prev i).1 < i ∧
    ∀ j : J, wt i j = wt (prev i).1 j - wt (prev i).1 (prev i).2 * Ctn (prev i).2 j := by
  decide +kernel

private theorem distinct : ∀ i j : I, (∀ a : J, wt i a = wt j a) → i = j := by
  decide +kernel

private theorem match_weights {w : Weights} (hw : GoodWeights w) :
    ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm J),
      (∀ i j, Ctn (τ i) (τ j) = Ctn i j) ∧ ∀ i j, w (σ i) (τ j) = wt i j := by
  obtain ⟨τ, hτ, r, hr⟩ := first hw
  have hall : ∀ i : I, ∃ t : I, ∀ j, w t (τ j) = wt i j := by
    intro i
    refine WellFoundedLT.induction (motive := fun a => ∃ t, ∀ j, w t (τ j) = wt a j) i ?_
    intro a ih
    by_cases h : a = 0
    · exact h.symm ▸ ⟨r, hr⟩
    obtain ⟨hp, he⟩ := prev_spec a h
    obtain ⟨u, hu⟩ := ih _ hp
    obtain ⟨t, ht⟩ := hw.2.2 u (τ (prev a).2)
    refine ⟨t, fun j => ?_⟩
    rw [ht, hu, hu, hτ, he]
  choose f hf using hall
  have hinj : Function.Injective f := by
    intro i j h
    exact distinct i j (fun a => by rw [← hf i a, ← hf j a, h])
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, τ, hτ, hf⟩

variable {K : Type} {a b : ℕ}

private theorem match_ops (K : Type) [Field K] {w : Weights} (hw : GoodWeights w) :
    ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm J), ∀ i s r t,
      op K w (τ i) s (σ r) (σ t) = op K wt i s r t := by
  obtain ⟨σ, τ, hτ, hσ⟩ := match_weights hw
  refine ⟨σ, τ, fun i s r t => ?_⟩
  have h : (∀ j, w (σ r) j = w (σ t) j + s * Ctn (τ i) j) ↔
      ∀ j, wt r j = wt t j + s * Ctn i j := by
    constructor
    · intro he j
      simpa only [hσ, hτ] using he (τ j)
    · intro he j
      obtain ⟨j, rfl⟩ := τ.surjective j
      rw [hσ, hσ, hτ, he]
  simp only [op, Matrix.of_apply, h]

private def pull (σ : Equiv.Perm I) (T : Ten K a b) : Ten K a b :=
  fun x y => T (σ ∘ x) (σ ∘ y)

private def pullC (σ : Equiv.Perm I) (C : Cub K) : Cub K :=
  fun x => C (σ ∘ x)

private theorem pull_back (σ : Equiv.Perm I) (T : Ten K a b) :
    pull σ.symm (pull σ T) = T := by
  funext x y
  simp only [pull, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]

private theorem pullC_back (σ : Equiv.Perm I) (C : Cub K) :
    pullC σ.symm (pullC σ C) = C := by
  funext x
  simp only [pullC, ← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp]

variable [Field K]

private theorem pullC_ne (σ : Equiv.Perm I) {C : Cub K} (hc : C ≠ 0) : pullC σ C ≠ 0 := by
  intro h
  apply hc
  rw [← pullC_back σ C, h]
  rfl

private theorem pull_inv {w : Weights} {σ : Equiv.Perm I} {τ : Equiv.Perm J}
    (ho : ∀ i s r t, op K w (τ i) s (σ r) (σ t) = op K wt i s r t)
    {T : Ten K a b} (hT : Inv w T) : Inv wt (pull σ T) := by
  intro i s hs x y
  simp only [pull, Function.comp_update, ← ho]
  apply Eq.trans _ (Eq.trans (hT (τ i) s hs (σ ∘ x) (σ ∘ y)) _)
  · exact Finset.sum_congr rfl fun j _ =>
      Equiv.sum_comp σ (fun t => op K w (τ i) s (σ (x j)) t *
        T (Function.update (σ ∘ x) j t) (σ ∘ y))
  · exact Finset.sum_congr rfl fun j _ =>
      (Equiv.sum_comp σ (fun t => op K w (τ i) s t (σ (y j)) *
        T (σ ∘ x) (Function.update (σ ∘ y) j t))).symm

private theorem pull_span (σ : Equiv.Perm I) {C D : Cub K} {left right : Prop} {T : Ten K a b}
    (h : T ∈ spanDisjoint C D a b left right) :
    pull σ T ∈ spanDisjoint (pullC σ C) (pullC σ D) a b left right := by
  unfold spanDisjoint at h
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, s, t, u, v, hl, hr, he⟩ := hf
    refine Submodule.subset_span ⟨r, s, t, u, v, hl, hr, fun x y => ?_⟩
    simp only [pull, he, pullC, Function.comp_def, σ.injective.eq_iff]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c _ _ hf => exact Submodule.smul_mem _ c hf

private def factor (K : Type) [Field K] (σ : Equiv.Perm I) : K :=
  ((Equiv.Perm.sign σ.symm : ℤ) : K)

private theorem factor_ne (K : Type) [Field K] [CharZero K] (σ : Equiv.Perm I) :
    factor K σ ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)

private theorem alt_pull (σ : Equiv.Perm I) (z : Word 27) :
    alt K (fun i => σ (z i)) = factor K σ * alt K z := by
  let M : Mat K := Matrix.of fun i j => if z i = j then 1 else 0
  have he : (Matrix.of fun i j : I => if σ (z i) = j then (1 : K) else 0) =
      M.submatrix id σ.symm := by
    ext i j
    simp only [Matrix.of_apply, M, Matrix.submatrix_apply, id_eq, σ.eq_symm_apply]
  unfold alt
  rw [he]
  exact Matrix.det_permute' σ.symm M

private theorem pull_padded (σ : Equiv.Perm I) (T : Ten K a b) (k l : ℕ)
    (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27)) (c d : K) :
    pull σ (padded T k l p q c d) =
      padded (pull σ T) k l p q (c * factor K σ) (d * factor K σ) := by
  funext x y
  simp only [pull, padded, Function.comp_def, alt_pull, mul_assoc]

end Raw

theorem of_standard {K : Type} [Field K] [CharZero K] {A : ℕ} {w : Weights}
    (hw : GoodWeights w) (h : Goal A K wt) : Goal A K w := by
  intro C D hc hd hs hi hj a b F hf k l hk hl hkl p q c d hcn hdn
  obtain ⟨σ, τ, ho⟩ := Raw.match_ops K hw
  have hs' : ∀ (z : Word 3) (π : Equiv.Perm (Fin 3)),
      Raw.pullC σ C (z ∘ π) = Raw.pullC σ C z ∧ Raw.pullC σ D (z ∘ π) = Raw.pullC σ D z :=
    fun z π => hs (σ ∘ z) π
  have hε := Raw.factor_ne K σ
  have hmem := h _ _ (Raw.pullC_ne σ hc) (Raw.pullC_ne σ hd) hs'
    (Raw.pull_inv ho hi) (Raw.pull_inv ho hj) a b (Raw.pull σ F) (Raw.pull_inv ho hf)
    k l hk hl hkl p q _ _ (mul_ne_zero hcn hε) (mul_ne_zero hdn hε)
  rw [← Raw.pull_padded] at hmem
  have hback := Raw.pull_span σ.symm hmem
  rwa [Raw.pull_back, Raw.pullC_back, Raw.pullC_back] at hback

end MCV
