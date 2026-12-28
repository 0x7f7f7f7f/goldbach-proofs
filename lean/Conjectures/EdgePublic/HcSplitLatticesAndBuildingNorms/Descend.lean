import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace SplitLat

private theorem strip_shift (d t : ℝ) (x : WithTop ℝ) (ht : t ≤ d)
    (h : ((-d : ℝ) : WithTop ℝ) ≤ x + (t : WithTop ℝ)) :
    ((-d-d : ℝ) : WithTop ℝ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_top
  | coe x =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    rw [WithTop.coe_le_coe]
    linarith

theorem descend : ∀ (L X Y G H B C I A Ω : Type) [Field L] [AddCommGroup X] [Module ℝ X]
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
    (∀ x : B, ∃ (g : G) (y : Y), x = g • p y) →
    (∀ (g h : G) y z, g • p y = h • p z ↔
      ∃ n ∈ N, z=act n y ∧ g⁻¹*h*n ∈ stab y) →
    (∀ h x, j (h • x) = f h • j x) → (∀ x, j (q x) = p (b+l x)) →
    0 ∈ K → (∀ h ∈ J, ∀ x ∈ K, h • q x = q x) →
    (∀ g (m : M), m ∈ V → tr g m ∈ V) →
    (∀ g ∈ N, normal g) →
    (∀ y, ∀ g ∈ stab y, ∀ m ∈ V, w y (tr g m) = w y m) →
    (∃ F : B → M → WithTop ℝ,
      (∀ y, ∀ m ∈ V, F (p y) m = w y m) ∧
      (∀ g x, ∀ m ∈ V, F (g • x) (tr g m) = F x m) ∧
      (∀ h x, ∀ m ∈ V, F (j (h • x)) (tr (f h) m) = F (j x) m) ∧
      (∀ x, ∀ m ∈ V, F (j (q x)) m = Finset.univ.inf fun ij : I × I =>
        if ω ij.1=ω ij.2 then v (m ij.1 ij.2) +
          ((τ ij.1 b + τ ij.1 (l x) - (τ ij.2 b + τ ij.2 (l x)):ℝ):WithTop ℝ)
        else ⊤) ∧
      ∀ h ∈ J, ∀ x ∈ K, ∀ m ∈ V, F (j (q x)) (tr (f h) m) = F (j (q x)) m) ∧
    (∃ c : ℝ, ∀ h ∈ J, ∀ i k u z : I, ω u=ω z →
      (c:WithTop ℝ) ≤ v (tr (f h) (Matrix.of fun a b => if a=u ∧ b=z then (1:L) else 0) i k)) ∧
    ∀ (E : Type) [AddCommGroup E] [Module L E] (D : E →ₗ[L] M)
      (Φ : Set (X →ₗ[ℝ] ℝ)), Function.Injective D →
      (∀ x, D x ∈ V) →
      (∀ α ∈ Φ, α ≠ 0 ∧ ∃ y : E, y ≠ 0 ∧ ∀ i k, D y i k ≠ 0 →
        (τ i-τ k).comp l = α) →
      Φ ⊆ {α | α ≠ 0 ∧ ∃ i k, ω i=ω k ∧ α = (τ i-τ k).comp l} := by
  intro L X Y G H B C I A Ω _ _ _ _ _ _ _ _ _ _ _ _ v τ ω M V good w
    ρ N T W act a U p stab f j q l b J K r tr normal root
    _ horb hrel hj hq hzero hfix hV hn hs
  clear T W good root
  have t1 (m : M) : tr 1 m = m := by
    simp [tr, r]
  have tm (g h : G) (m : M) : tr g (tr h m) = tr (g*h) m := by
    simp only [tr, r, mul_inv_rev, map_mul, Units.val_mul, mul_assoc]
  choose γ η hrep using horb
  let F := fun (x : B) (m : M) => w (η x) (tr (γ x)⁻¹ m)
  have val (g : G) (y : Y) (m : M) (hm : m ∈ V) :
      F (g • p y) m = w y (tr g⁻¹ m) := by
    let x := g • p y
    obtain ⟨n, hnN, hy, hstab⟩ := (hrel (γ x) g (η x) y).mp (hrep x).symm
    have hv := hV n⁻¹ _ (hV g⁻¹ m hm)
    have h₁ := hs (η x) _ hstab _ hv
    have h₂ := hn n hnN (η x) _ hv
    rw [tm, tm, mul_inv_cancel_right, mul_inv_cancel_right] at h₁
    rw [tm, mul_inv_cancel, t1, ← hy] at h₂
    exact h₁.trans h₂.symm
  have base (y : Y) (m : M) (hm : m ∈ V) : F (p y) m = w y m := by
    simpa only [one_smul, inv_one, t1] using val 1 y m hm
  have equiv (g : G) (x : B) (m : M) (hm : m ∈ V) :
      F (g • x) (tr g m) = F x m := by
    rw [hrep x]
    rw [← mul_smul, val _ _ _ (hV g m hm), val (γ x) (η x) m hm, tm, mul_inv_rev,
      inv_mul_cancel_right]
  have jeq (h : H) (x : C) (m : M) (hm : m ∈ V) :
      F (j (h • x)) (tr (f h) m) = F (j x) m := by
    rw [hj, equiv _ _ _ hm]
  have stay (h : H) (hh : h ∈ J) (x : X) (hx : x ∈ K) (m : M) (hm : m ∈ V) :
      F (j (q x)) (tr (f h) m) = F (j (q x)) m := by
    simpa only [hfix h hh x hx] using jeq h (q x) m hm
  refine ⟨⟨F, base, equiv, jeq, ?_, stay⟩, ?_, ?_⟩
  · intro x m hm
    rw [hq, base _ m hm]
    simp only [w, map_add]
  · obtain ⟨d, hd⟩ := Finite.bddAbove_range (fun ik : I × I => τ ik.1 b - τ ik.2 b)
    have bound (i k : I) : τ i b - τ k b ≤ d := hd ⟨(i,k), rfl⟩
    refine ⟨-d-d, ?_⟩
    intro h hh i k u z huz
    let e : M := Matrix.of fun a b => if a=u ∧ b=z then (1:L) else 0
    have he : e ∈ V := by
      intro a b hab
      change (if a=u ∧ b=z then (1:L) else 0) = 0
      exact ite_eq_right (fun ⟨ha,hb⟩ => hab (ha ▸ hb ▸ huz))
    have ht := hV (f h) e he
    by_cases hik : ω i = ω k
    · have hinv := stay h hh 0 hzero e he
      rw [hq, map_zero, add_zero, base _ _ ht, base _ _ he] at hinv
      have low : ((-d : ℝ) : WithTop ℝ) ≤ w b e := by
        apply Finset.le_inf
        rintro ⟨a,b'⟩ _
        dsimp only
        split
        · change _ ≤ v (if a=u ∧ b'=z then (1:L) else 0) + _
          split
          · rw [v.map_one, zero_add, WithTop.coe_le_coe]
            linarith [bound b' a]
          · simp [v.map_zero]
        · exact le_top
      rw [← hinv] at low
      apply strip_shift d _ _ (bound i k)
      unfold w at low
      have aux := low.trans (Finset.inf_le (mem_univ (i,k)))
      simpa only [ite_eq_left hik] using aux
    · change _ ≤ v (tr (f h) e i k)
      rw [ht i k hik, v.map_zero]
      exact le_top
  · intro E _ _ D Φ hinj hDV hΦ α hα
    obtain ⟨ha, y, hy, hall⟩ := hΦ α hα
    have ex : ∃ i k, D y i k ≠ 0 := by
      by_contra! hz
      exact hy (hinj (by rw [map_zero]; exact Matrix.ext hz))
    obtain ⟨i,k,hik⟩ := ex
    exact ⟨ha, i, k, by_contra fun h => hik (hDV y i k h), (hall i k hik).symm⟩

end SplitLat
