import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace SplitLat

private theorem val_sum {L : Type} [Field L] (v : AddValuation L (WithTop ℝ))
    (b : WithTop ℝ) (s : Finset ℕ) (f : ℕ → L) (h : ∀ i ∈ s, b ≤ v (f i)) :
    b ≤ v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact le_trans (le_min (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))) (v.map_add _ _)

private theorem close_sym {G : Type} [Group G] (S : Set G) (P : G → Prop)
    (symm : ∀ g ∈ S, g⁻¹ ∈ S) (base : ∀ g ∈ S, P g) (one : P 1)
    (mul : ∀ g h, g ∈ Subgroup.closure S → h ∈ Subgroup.closure S →
      P g → P h → P (g * h)) :
    ∀ g ∈ Subgroup.closure S, P g := by
  intro g hg
  refine Subgroup.closure_induction_left (p := fun x _ => P x) one ?_ ?_ hg
  · intro x hx y hy ih
    exact mul x y (Subgroup.subset_closure hx) hy (base x hx) ih
  · intro x hx y hy ih
    exact mul _ y (Subgroup.subset_closure (symm x hx)) hy (base _ (symm x hx)) ih

theorem normal : ∀ (L X Y G H B C I A Ω : Type) [Field L] [AddCommGroup X] [Module ℝ X]
      [AddCommGroup Y] [Module ℝ Y] [Group G] [Group H] [MulAction G B]
      [MulAction H C] [Fintype I] [DecidableEq I] [DecidableEq Ω]
      (v : AddValuation L (WithTop ℝ)) (τ : I → Y →ₗ[ℝ] ℝ) (ω : I → Ω),
    let M := Matrix I I L
    let V := {m : M | ∀ i j, ω i ≠ ω j → m i j=0}
    let good := fun y z : Y => fun m : M => ∀ i j, ω i=ω j →
      ((τ j y-τ i z:ℝ):WithTop ℝ) ≤ v (m i j)
    let w := fun y : Y => fun m : M => Finset.univ.inf fun ij : I × I =>
      if ω ij.1=ω ij.2 then v (m ij.1 ij.2) +
        ((τ ij.1 y-τ ij.2 y:ℝ):WithTop ℝ) else ⊤
    ∀ (ρ : G →* Mˣ) (N : Subgroup G) (T W : Set G) (act : G → Y → Y)
      (a : A → Y →ₗ[ℝ] ℝ) (U : A → L → G)
      (p : Y → B) (stab : Y → Subgroup G) (f : H →* G) (j : C → B)
      (q : X → C) (l : X →ₗ[ℝ] Y) (b : Y) (J : Subgroup H) (K : Set X),
    let r := fun g => (ρ g : M)
    let tr := fun g m => r g*m*r g⁻¹
    let normal := fun g => ∀ y, ∀ m ∈ V, w (act g y) (tr g m) = w y m
    let root := fun y => {g | ∃ k u, g=U k u ∧ ((-a k y:ℝ):WithTop ℝ) ≤ v u}
    (∀ g, r g ∈ V) →
    N = Subgroup.closure (W ∪ T) →
    (∀ g ∈ N, ∀ y, p (act g y) = g • p y) → Function.Injective p →
    (∀ g ∈ W, ∀ y i j, r g i j ≠ 0 → 0 ≤ v (r g i j) ∧ τ i (act g y) = τ j y) →
    (∀ g ∈ W, g⁻¹ ∈ W) → (∀ g ∈ T, g⁻¹ ∈ T) →
    (∀ g ∈ T, (∀ i j, i ≠ j → r g i j = 0) ∧
      ∀ i y, v (r g i i) = ((τ i y-τ i (act g y):ℝ):WithTop ℝ)) →
    (∀ k u, (U k u)⁻¹ = U k (-u)) →
    (∀ k i j, ∃ d : ℕ, ∃ c : ℕ → L,
      (∀ n, n ≤ d → 0 ≤ v (c n) ∧ (c n ≠ 0 → τ i-τ j = n • a k)) ∧
      ∀ u, r (U k u) i j = ∑ n ∈ Finset.range (d+1), c n*u^n) →
    (∀ y, stab y = Subgroup.closure ({g | g ∈ N ∧ act g y=y} ∪ root y)) →
    (    (∀ g (m : M), m ∈ V → tr g m ∈ V) ∧
    (∀ (g : G) y z, good y z (r g) → good z y (r g⁻¹) →
      ∀ m ∈ V, w z (tr g m) = w y m)) →
    (∀ g ∈ N, normal g) ∧
    (∀ y, ∀ g ∈ root y, good y y (r g) ∧ good y y (r g⁻¹) ∧
      ∀ m ∈ V, w y (tr g m) = w y m) ∧
    (∀ y, ∀ g ∈ stab y, ∀ m ∈ V, w y (tr g m) = w y m) := by
  intro L X Y G H B C I A Ω _ _ _ _ _ _ _ _ _ _ _ _ v τ ω M V good w
    ρ N T W act a U p stab f j q l b J K r tr normal root
    _ hN heq hinj hW hWi hTi hT hU hexp hstab hw
  subst N
  have tr1 (m : M) : tr 1 m = m := by simp [tr, r]
  have trmul (g h : G) (m : M) : tr (g * h) m = tr g (tr h m) := by
    simp only [tr, r, map_mul, Units.val_mul, mul_inv_rev, mul_assoc]
  have actinv (g : G) (hg : g ∈ Subgroup.closure (W ∪ T)) (y : Y) :
      act g⁻¹ (act g y) = y := by
    apply hinj
    rw [heq _ (Subgroup.inv_mem _ hg), heq g hg, inv_smul_smul]
  have symm : ∀ g ∈ W ∪ T, g⁻¹ ∈ W ∪ T := by
    rintro g (hg|hg)
    · exact Or.inl (hWi g hg)
    · exact Or.inr (hTi g hg)
  have gen : ∀ g ∈ W ∪ T, ∀ y, good y (act g y) (r g) := by
    rintro g (hg|hg) y i k _
    · by_cases hz : r g i k = 0
      · rw [hz, v.map_zero]; exact le_top
      obtain ⟨hv, ht⟩ := hW g hg y i k hz
      simpa only [ht, sub_self, WithTop.coe_zero] using hv
    · by_cases hi : i = k
      · subst k
        exact ((hT g hg).2 i y).ge
      rw [(hT g hg).1 i k hi, v.map_zero]
      exact le_top
  have hn : ∀ g ∈ Subgroup.closure (W ∪ T), normal g := by
    refine close_sym _ normal symm ?_ ?_ ?_
    · intro g hg y
      have h := gen _ (symm g hg) (act g y)
      rw [actinv g (Subgroup.subset_closure hg)] at h
      exact hw.2 g y _ (gen g hg y) h
    · intro y m _
      have h : act 1 y = y := hinj (by rw [heq _ (Subgroup.one_mem _), one_smul])
      rw [h, tr1]
    · intro g h hg hh eg eh y m hm
      have e : act (g * h) y = act g (act h y) := by
        apply hinj
        rw [heq _ (Subgroup.mul_mem _ hg hh), heq g hg, heq h hh, mul_smul]
      rw [e, trmul, eg _ _ (hw.1 h m hm), eh y m hm]
  have ri : ∀ y, ∀ g ∈ root y, g⁻¹ ∈ root y := by
    rintro y _ ⟨k,u,rfl,hu⟩
    exact ⟨k,-u,hU k u, by rw [v.map_neg]; exact hu⟩
  have rg : ∀ y, ∀ g ∈ root y, good y y (r g) := by
    rintro y _ ⟨k,u,rfl,hu⟩ i t _
    obtain ⟨d,c,hc,hr⟩ := hexp k i t
    rw [hr]
    apply val_sum
    intro n hmem
    obtain ⟨hv,ht⟩ := hc n (Nat.le_of_lt_succ (mem_range.mp hmem))
    by_cases hz : c n = 0
    · rw [hz, zero_mul, v.map_zero]; exact le_top
    have e : τ t y - τ i y = n • (-a k y) := by
      rw [← neg_sub, ← LinearMap.sub_apply, ht hz, LinearMap.smul_apply, smul_neg]
    rw [e, WithTop.coe_nsmul, v.map_mul, v.map_pow]
    exact le_trans (nsmul_le_nsmul_right hu n) (le_add_of_nonneg_left hv)
  have hr : ∀ y, ∀ g ∈ root y, good y y (r g) ∧ good y y (r g⁻¹) ∧
      ∀ m ∈ V, w y (tr g m) = w y m := by
    intro y g hg
    exact ⟨rg y g hg, rg y _ (ri y g hg), hw.2 g y y (rg y g hg) (rg y _ (ri y g hg))⟩
  refine ⟨hn, hr, ?_⟩
  intro y
  rw [hstab]
  refine close_sym _ (fun g => ∀ m ∈ V, w y (tr g m) = w y m) ?_ ?_ ?_ ?_
  · rintro g (⟨hg,hy⟩|hg)
    · exact Or.inl ⟨Subgroup.inv_mem _ hg, by simpa only [hy] using actinv g hg y⟩
    · exact Or.inr (ri y g hg)
  · rintro g (⟨hg,hy⟩|hg)
    · simpa only [hy] using hn g hg y
    · exact (hr y g hg).2.2
  · intro m _
    rw [tr1]
  · intro g h _ _ eg eh m hm
    rw [trmul, eg _ (hw.1 h m hm), eh m hm]

end SplitLat
