import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.InvSwap
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Tensor
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.ActPadded
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Place

noncomputable section
open scoped Classical Matrix
namespace MCV

variable {c : Cub ℚ} {A a b k l : ℕ}

namespace PlaceBoth

private theorem cubic_left {f : Func} (hf : f ∈ cubicAlg c) :
    (fun M _ => f M : Bi) ∈ placeAlg c c True False := by
  unfold cubicAlg at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    apply Algebra.subset_adjoin
    exact Or.inl ⟨trivial, z, rfl⟩
  | algebraMap r => exact (placeAlg c c True False).algebraMap_mem r
  | add _ _ _ _ h g => exact Subalgebra.add_mem _ h g
  | mul _ _ _ _ h g => exact Subalgebra.mul_mem _ h g

private theorem cross_mem (y z : Word b) :
    (fun M N : Mat ℚ => liftMat (N * Mᵀ) y z) ∈ placeAlg c c True False := by
  have he : (fun M N : Mat ℚ => liftMat (N * Mᵀ) y z) =
      ∏ j, (fun M N : Mat ℚ => pair M N (z j) (y j)) := by
    funext M N
    simp only [liftMat, Matrix.mul_apply, Matrix.transpose_apply, Finset.prod_apply, pair]
    refine Finset.prod_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  refine Subalgebra.prod_mem _ fun j _ => ?_
  apply Algebra.subset_adjoin
  exact Or.inr (Or.inr ⟨z j, y j, rfl⟩)

-- The determinant factor clears the singular case before inverting the first matrix.
private theorem left_expand (F : Ten ℚ a b) (hk : 0 < k) (x : Word a) (y : Word b)
    (M N : Mat ℚ) :
    M.det ^ k * act M N F x y =
      ∑ z, (M.det ^ k * act M (M⁻¹)ᵀ F x z) * liftMat (N * Mᵀ) y z := by
  by_cases hm : M.det = 0
  · simp [hm, zero_pow hk.ne']
  have he := act_mul 1 (N * Mᵀ) M (M⁻¹)ᵀ F
  rw [one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm), Matrix.transpose_one, mul_one] at he
  have hact (G : Ten ℚ a b) :
      act 1 (N * Mᵀ) G x y = ∑ z, G x z * liftMat (N * Mᵀ) y z := by
    simp [act, liftMat_one, mul_ite, ite_mul]
  rw [he, hact, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end PlaceBoth

open PlaceBoth

theorem left_place (ha : 0 < A) (h : AllLarge c A) : LeftPlace c A := by
  intro a b F hf k hk x y
  have hk' : 0 < k := (Nat.mul_pos ha (Nat.succ_pos _)).trans_le hk
  let f : Word b → Bi := fun z M _ => M.det ^ k * act M (M⁻¹)ᵀ F x z
  let g : Word b → Bi := fun z M N => liftMat (N * Mᵀ) y z
  have he : (fun M N : Mat ℚ => M.det ^ k * act M N F x y) = ∑ z, f z * g z := by
    funext M N
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact left_expand F hk' x y M N
  rw [he]
  refine Subalgebra.sum_mem _ fun z _ => ?_
  exact Subalgebra.mul_mem _ (cubic_left (h a b F hf k hk x z)) (cross_mem y z)

namespace PlaceBoth

private theorem widen {p q : Prop} (hp : p) {f : Bi} (hf : f ∈ placeAlg c c True False) :
    f ∈ placeAlg c c p q := by
  refine (show placeAlg c c True False ≤ placeAlg c c p q from Algebra.adjoin_le ?_) hf
  rintro g (⟨_, z, rfl⟩ | ⟨h, _⟩ | ⟨i, j, rfl⟩)
  · apply Algebra.subset_adjoin
    exact Or.inl ⟨hp, z, rfl⟩
  · exact h.elim
  · apply Algebra.subset_adjoin
    exact Or.inr (Or.inr ⟨i, j, rfl⟩)

private theorem switch {p q : Prop} (hq : q) {f : Bi} (hf : f ∈ placeAlg c c True False) :
    (fun M N => f N M : Bi) ∈ placeAlg c c p q := by
  unfold placeAlg at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨_, z, rfl⟩ | ⟨h, _⟩ | ⟨i, j, rfl⟩
    · apply Algebra.subset_adjoin
      exact Or.inr (Or.inl ⟨hq, z, rfl⟩)
    · exact h.elim
    · apply Algebra.subset_adjoin
      refine Or.inr (Or.inr ⟨j, i, ?_⟩)
      funext M N
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | algebraMap r => exact (placeAlg c c p q).algebraMap_mem r
  | add _ _ _ _ h g => exact Subalgebra.add_mem _ h g
  | mul _ _ _ _ h g => exact Subalgebra.mul_mem _ h g

private theorem right_coef (h : LeftPlace c A) (F : Ten ℚ a b) (hf : Inv wt F)
    (hl : A * (a + b + 1) ≤ l) {p q : Prop} (hq : q) (x : Word a) (y : Word b) :
    (fun M N : Mat ℚ => N.det ^ l * act M N F x y) ∈ placeAlg c c p q := by
  have hr (M N : Mat ℚ) : act M N F x y = act N M (fun y x => F x y) y x := by
    rw [act, act, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp_rw [hr]
  exact switch hq (h b a _ (inv_swap hf) l (by rwa [Nat.add_comm b a]) y x)

private theorem right_det (h : LeftPlace c A) (hl : A ≤ l) {p q : Prop} (hq : q) :
    (fun _ N : Mat ℚ => N.det ^ l) ∈ placeAlg c c p q := by
  let F : Ten ℚ 0 0 := fun _ _ => 1
  have hf : Inv wt F := by simp [Inv]
  have he (M N : Mat ℚ) : act M N F 0 0 = 1 := by simp [act, liftMat, F, Word]
  simpa only [he, mul_one] using
    (right_coef h F hf (l := l) (by simpa using hl) (p := p) hq 0 0)

private theorem both_coef (ha : 0 < A) (h : LeftPlace c A) (F : Ten ℚ a b) (hf : Inv wt F)
    (hk : k = 0 ∨ A * (a + b + 1) ≤ k) (hl : l = 0 ∨ A * (a + b + 1) ≤ l)
    (hkl : 0 < k + l) (x : Word a) (y : Word b) :
    (fun M N : Mat ℚ => M.det ^ k * act M N F x y * N.det ^ l) ∈
      placeAlg c c (0 < k) (0 < l) := by
  have hp : 0 < A * (a + b + 1) := Nat.mul_pos ha (Nat.succ_pos _)
  rcases hk with rfl | hk
  · have hl' : 0 < l := by omega
    simpa only [pow_zero, one_mul, mul_one, mul_comm] using
      (right_coef h F hf (hl.resolve_left hl'.ne') (p := 0 < (0 : ℕ)) hl' x y)
  · have hx := widen (q := 0 < l) (hp.trans_le hk) (h a b F hf k hk x y)
    rcases hl with rfl | hl
    · simpa only [pow_zero, mul_one] using hx
    · have hle : A ≤ l := (Nat.le_mul_of_pos_right A (Nat.succ_pos _)).trans hl
      exact Subalgebra.mul_mem _ hx (right_det h hle (hp.trans_le hl))

end PlaceBoth

theorem rat_goal (ha : 0 < A) (h : LeftPlace c A) : RatGoal A c := by
  intro a b F hf k l hk hl hkl p q
  apply place_of_act
  intro x y
  let x₀ : Word a := fun i => x (p (.inl i))
  let y₀ : Word b := fun i => y (q (.inl i))
  let α := ∏ j : Fin k, alt ℚ (fun i => x (p (.inr (j,i))))
  let β := ∏ j : Fin l, alt ℚ (fun i => y (q (.inr (j,i))))
  have he : (fun M N : Mat ℚ => act M N (padded F k l p q 1 1) x y) =
      (α * β) • (fun M N : Mat ℚ => M.det ^ k * act M N F x₀ y₀ * N.det ^ l) := by
    funext M N
    simp only [act_padded, padded, Pi.smul_apply, smul_eq_mul, one_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, α, β, x₀, y₀]
    ring
  rw [he]
  exact Subalgebra.smul_mem _ (both_coef ha h F hf hk hl hkl x₀ y₀) _

end MCV
