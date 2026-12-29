import Mathlib

namespace ExteriorLayers

open Finset Module

variable {K : Type} [Field K] {k : ℕ} {E : Type} [AddCommGroup E] [Module K E]

lemma singles {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] (x : ∀ i, W i) :
    (∑ i, (Pi.single i (x i) : ∀ j, W j)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact Pi.single_eq_same _ _
  · intro i _ hij
    exact Pi.single_eq_of_ne hij.symm _
  · simp

lemma onto {W : Finset (Fin k) → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (p : E →ₗ[K] ∀ I, W I)
    (h : ∀ J (v : W J), ∃ x, p x J = v ∧ ∀ I, ¬ I ⊆ J → p x I = 0) :
    Function.Surjective p := by
  have one (J : Finset (Fin k)) (v : W J) : Pi.single J v ∈ p.range := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      obtain ⟨x,hx,hz⟩ := h J v
      subst v
      let f : Finset (Fin k) → ∀ I, W I := fun I => Pi.single I (p x I)
      have he : (∑ I ∈ univ.erase J, f I) + f J = p x :=
        (Finset.sum_erase_add _ _ (mem_univ J)).trans (singles (p x))
      change f J ∈ p.range
      have hs : (∑ I ∈ univ.erase J, f I) ∈ p.range := by
        apply Submodule.sum_mem
        intro I hi
        by_cases hs : I ⊆ J
        · exact ih I (Finset.ssubset_iff_subset_ne.mpr ⟨hs,(mem_erase.mp hi).1⟩) _
        · simp [f,hz I hs]
      rw [eq_sub_of_add_eq' he]
      exact p.range.sub_mem ⟨x,rfl⟩ hs
  intro y
  change y ∈ p.range
  rw [← singles y]
  exact p.range.sum_mem fun J _ => one J _

lemma diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    {W Z : ι → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    [∀ j, AddCommGroup (Z j)] [∀ j, Module K (Z j)] [∀ j, Module.Finite K (Z j)]
    [Module.Finite K E] (p : E →ₗ[K] ∀ j, W j) (f : ∀ j, Z j →ₗ[K] W j)
    (inj : ∀ j, Function.Injective (f j))
    (lift : ∀ j z, ∃ x : E, p x j = f j z ∧ ∀ i, i ≠ j → p x i = 0) :
    (∑ j, finrank K (Z j)) ≤ finrank K E := by
  let F := LinearMap.piMap f
  have hi : Function.Injective F := by
    intro x y he
    funext j
    exact inj j (congrFun he j)
  have hr : F.range ≤ p.range := by
    rintro _ ⟨x,rfl⟩
    rw [← singles (F x)]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨y,hy,hz⟩ := lift j (x j)
    refine ⟨y,?_⟩
    funext i
    by_cases h : i = j
    · subst i; rw [Pi.single_eq_same]; exact hy
    · rw [Pi.single_eq_of_ne h,hz i h]
  have hh := (Submodule.finrank_mono hr).trans p.finrank_range_le
  rwa [LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype] at hh

lemma upper {a c h : ℕ} (u : (Fin a → K) →ₗ[K] (Fin h → K))
    (v : (Fin h → K) →ₗ[K] (Fin c → K)) (he : u.range = v.ker) : h ≤ a + c := by
  have hx := v.finrank_range_add_finrank_ker
  have hu := u.finrank_range_le
  have hv := v.range.finrank_le
  rw [he] at hu
  simp only [Module.finrank_pi, Fintype.card_fin] at hx hu hv
  omega

lemma layers (k : ℕ) (g : ℕ → ℕ) :
    (∑ J : Finset (Fin k), (g J.card + g (J.card + 1))) =
      ∑ j ∈ range (k + 2), Nat.choose (k+1) j * g j := by
  have hcard : ∀ J ∈ (univ : Finset (Finset (Fin k))), J.card ∈ range (k + 1) := by
    intro J _
    rw [mem_range, Nat.lt_succ_iff]
    simpa using J.card_le_univ
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hcard]
  trans ∑ j ∈ range (k + 1), Nat.choose k j * (g j + g (j+1))
  · refine sum_congr rfl ?_
    intro j _
    have hf : (univ.filter (fun J : Finset (Fin k) => J.card = j)) =
        powersetCard j univ := by
      ext J
      simp [mem_powersetCard]
    rw [hf]
    trans ∑ _J ∈ powersetCard j (univ : Finset (Fin k)), (g j + g (j+1))
    · refine sum_congr rfl ?_
      intro J hJ
      rw [(mem_powersetCard.mp hJ).2]
    · simp [card_powersetCard]
  · have aux : (∑ j ∈ range (k+1), Nat.choose k j * g j) =
        (∑ j ∈ range (k+1), Nat.choose k (j+1) * g (j+1)) + g 0 := by
      have he := sum_range_succ' (fun j => Nat.choose k j * g j) (k+1)
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
        zero_mul, add_zero, Nat.choose_zero_right, one_mul] at he
      exact he
    simp_rw [mul_add]
    rw [sum_add_distrib, aux, sum_range_succ' (fun j => Nat.choose (k+1) j * g j) (k+1)]
    simp_rw [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul]
    ac_rfl

lemma total (n : ℕ) (N : ℤ) (P G : ℤ → ℕ)
    (hs : ∀ i, N < |i| → G i = 0 ∧ P i = 0)
    (hp : ∀ i : ℤ, (∑ j ∈ range (n+1), Nat.choose n j * G (i - (j : ℤ))) ≤ P i) :
    2 ^ n * (∑ i ∈ Icc (-N) N, G i) ≤ ∑ i ∈ Icc (-N) N, P i := by
  have hg (i : ℤ) (h : G i ≠ 0) : i ∈ Icc (-N) N := by
    rw [mem_Icc, ← abs_le]
    exact le_of_not_gt (fun hi => h (hs i hi).1)
  have shift (j : ℕ) (hj : j ∈ range (n+1)) :
      (∑ i ∈ Icc (-N) N, G i) = ∑ i ∈ Icc (-N) N, G (i - (j : ℤ)) := by
    apply sum_bij_ne_zero (fun i _ _ => i + (j : ℤ))
    · intro i _ h
      rw [mem_Icc, ← abs_le]
      apply le_of_not_gt
      intro ht
      have hl := Finset.single_le_sum
        (f := fun l : ℕ => Nat.choose n l * G (i + (j:ℤ) - (l:ℤ)))
        (fun l _ => Nat.zero_le _) hj
      have hx := hl.trans (hp _)
      rw [add_sub_cancel_right, (hs _ ht).2] at hx
      exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj)))
        (Nat.pos_of_ne_zero h))) hx
    · intro a _ _ b _ _ e
      exact add_right_cancel e
    · intro i _ h
      exact ⟨_,hg _ h,h,sub_add_cancel i (j:ℤ)⟩
    · intro i _ _
      rw [add_sub_cancel_right]
  rw [← Nat.sum_range_choose, Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum (fun i _ => hp i))
  rw [sum_comm (s := Icc (-N) N)]
  apply sum_le_sum
  intro j hj
  rw [shift j hj, Finset.mul_sum]

end ExteriorLayers

theorem Conjectures.LanglandsBridges.LeviFlagExteriorLoss : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K]
      (k m b : ℕ) (q M N : ℤ) (P G A Y : ℤ → ℕ),
      2 ≤ k → 0 < b → 0 ≤ N →
      (∀ i, (N < |i| → G i = 0 ∧ P i = 0)) →
      let V := fun n : ℕ => Fin n → K
      let U := fun i : ℤ => V (G i) × V (G (i - 1))
      let S := Finset (Fin k)
      let T := fun i : ℤ => (J : S) → U (i - (J.card : ℤ))
      let d := q - M
      ∀ (R : ℤ → S → ℕ)
        (proj : ∀ i, V (P i) →ₗ[K] T i)
        (sp : ∀ i, V (P i) →ₗ[K] V (Y i))
        (f : ∀ i, V (A i) →ₗ[K] U i)
        (L : ∀ i, Submodule K (V (A i)))
        (top : ∀ i J, V (R i J) →ₗ[K] V (A (i - (J.card : ℤ))))
        (ev : ∀ i J, V (R i J) →ₗ[K] V (P i)),
        (∀ i, Function.Surjective (f i)) →
        m * b ≤ Module.finrank K ↥(L d) →
        Set.InjOn (f d) (L d : Set (V (A d))) →
        (∀ i J, Function.Surjective (top i J)) →
        (∀ (i : ℤ) (J : S), ∀ x ∈ L (i - (J.card : ℤ)),
          ∃ y, top i J y = x ∧ sp i (ev i J y) = 0) →
        (∀ i J y, proj i (ev i J y) J = f (i - (J.card : ℤ)) (top i J y) ∧
          ∀ I : S, (¬ I ⊆ J → proj i (ev i J y) I = 0)) →
        (∀ i, Function.Surjective (proj i)) ∧
        (∀ i, Module.finrank K (T i) =
          ∑ j ∈ Finset.range (k + 2), Nat.choose (k + 1) j * G (i - (j : ℤ))) ∧
        2 ^ (k + 1) * (∑ i ∈ Finset.Icc (-N) N, G i) ≤
          (∑ i ∈ Finset.Icc (-N) N, P i) ∧
        (∀ s : ℕ, s ≤ k →
          let i := d + (s : ℤ)
          Nat.choose k s * m * b ≤ Module.finrank K ↥(LinearMap.ker (sp i))) ∧
        (∀ (i : ℤ) (a c : ℕ) (u : V a →ₗ[K] V (P i)) (v : V (P i) →ₗ[K] V c),
          (LinearMap.range u = LinearMap.ker v →
            Module.finrank K (T i) ≤ a + c)) ∧
        (∀ s : ℕ, s ≤ k →
          let i := d + (s : ℤ)
          ∀ (a c h : ℕ) (u : V a →ₗ[K] V h) (v : V h →ₗ[K] V c)
            (w : V h →ₗ[K] V (P i)),
            (LinearMap.range u = LinearMap.ker v →
              LinearMap.range w = LinearMap.ker (sp i) →
              Nat.choose k s * m * b ≤ a + c))) := by
  classical
  intro K _ _ k m b q M N P G A Y _ _ _ hs V U S T d R proj sp f L top ev
    hf hL hinj htop hlift he
  have dim (n : ℕ) : Module.finrank K (V n) = n := by simp [V]
  have onto (i : ℤ) : Function.Surjective (proj i) := by
    apply ExteriorLayers.onto (W := fun J : S => U (i - (J.card : ℤ)))
    intro J v
    obtain ⟨x,hx⟩ := hf _ v
    obtain ⟨y,hy⟩ := htop i J x
    exact ⟨ev i J y, by rw [(he i J y).1,hy,hx],(he i J y).2⟩
  have hdim (i : ℤ) : Module.finrank K (T i) =
      ∑ j ∈ Finset.range (k + 2), Nat.choose (k + 1) j * G (i - (j : ℤ)) := by
    unfold T U S
    rw [Module.finrank_pi_fintype, ← ExteriorLayers.layers k (fun j => G (i - (j:ℤ)))]
    apply Finset.sum_congr rfl
    intro J _
    rw [Module.finrank_prod,dim,dim,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
  have hproj (i : ℤ) : Module.finrank K (T i) ≤ P i := by
    simpa only [dim] using LinearMap.finrank_le_finrank_of_surjective (onto i)
  have loss (s : ℕ) : Nat.choose k s * m * b ≤
      Module.finrank K (LinearMap.ker (sp (d + (s : ℤ)))) := by
    let i := d + (s : ℤ)
    let B := Finset.powersetCard s (Finset.univ : Finset (Fin k))
    let D : ↥B → ℤ := fun J => i - (J.val.card : ℤ)
    have de (J : ↥B) : D J = d := by
      dsimp [D, i]
      rw [(Finset.mem_powersetCard.mp J.property).2,add_sub_cancel_right]
    let p : (sp i).ker →ₗ[K] (∀ J : ↥B, U (D J)) :=
      LinearMap.pi fun J => (LinearMap.proj J.val).comp ((proj i).comp (sp i).ker.subtype)
    let F : ∀ J : ↥B, ↥(L (D J)) →ₗ[K] U (D J) :=
      fun J => (f (D J)).comp (L (D J)).subtype
    have hF (J : ↥B) : Function.Injective (F J) := by
      change Function.Injective ((f (D J)).comp (L (D J)).subtype)
      rw [de]
      intro a c h
      exact Subtype.ext (hinj a.property c.property h)
    have hdiag : (∑ J : ↥B, Module.finrank K ↥(L (D J))) ≤ Module.finrank K (sp i).ker := by
      apply ExteriorLayers.diagonal p F hF
      intro J z
      obtain ⟨y,hy,hz⟩ := hlift i J.val z.val z.property
      refine ⟨⟨ev i J.val y,hz⟩,?_,?_⟩
      · change proj i (ev i J.val y) J.val = f _ z.val
        rw [(he i J.val y).1,hy]
      · intro H hne
        apply (he i J.val y).2 H.val
        intro h
        apply hne
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le h
        rw [(Finset.mem_powersetCard.mp J.property).2, (Finset.mem_powersetCard.mp H.property).2]
    refine le_trans ?_ hdiag
    trans ∑ _J : ↥B, m*b
    · simp [B,Finset.card_powersetCard,mul_assoc]
    · apply Finset.sum_le_sum
      intro J _
      rw [de]
      exact hL
  refine ⟨onto,hdim,?_,fun s _ => loss s,?_,?_⟩
  · apply ExteriorLayers.total (k+1) N P G hs
    intro i
    rw [← hdim]
    exact hproj i
  · intro i a c u v huv
    exact (hproj i).trans (ExteriorLayers.upper u v huv)
  · intro s _ i a c h u v w huv hw
    have hr := w.finrank_range_le
    rw [hw,dim] at hr
    exact (loss s).trans (hr.trans (ExteriorLayers.upper u v huv))
