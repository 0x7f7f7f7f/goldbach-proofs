import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Stitch

open Finset

private theorem alongCycle {X : Type} [Finite X] {v : Equiv.Perm X}
    {x y : X} (h : v.SameCycle x y) (P : X → Prop)
    (step : ∀ i, P i → P (v i)) (hx : P x) : P y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact step _ ih

open Equiv
namespace Fibre
theorem merge {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {g : ℕ} (hg : 0 < g) (a : A) (p : Perm A)
    (z : A → Fin g) (u : Perm (Fin g))
    (hu : u.IsCycleOn Set.univ) (hz : ∀ x, z (x+a) = u (z x))
    (he : ∀ x y, z x = z y ↔ p.SameCycle x y)
    (M : Finset A) (hs : single M a) (hn : M.card = g-1) (hi : Set.InjOn z (M : Set A)) :
    joined a p M
    := by
  classical
  intro f away hem
  have cyc (i j : Fin g) : u.SameCycle i j := hu.2 (Set.mem_univ i) (Set.mem_univ j)
  have zp (x : A) : z x = z (p x) := (he _ _).mpr Perm.SameCycle.rfl.apply_right
  have missing : (univ \ M.image z).card = 1 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (M.image z))
    rw [card_image_of_injOn hi, hn, card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨k, hk⟩ := card_eq_one.mp missing
  have absent : k ∉ M.image z :=
    (mem_sdiff.mp (show k ∈ univ \ M.image z by rw [hk]; exact mem_singleton_self _)).2
  let d (x : A) := f x - f (p x)
  let mask (j : Fin g) (x : A) := if x ∈ M then (if z x = j then d x else 0) else 0
  let w (j : Fin g) := ∑ x, mask j x
  have step (x : A) (hx : x ∈ M) : d (x+a) = d x := by
    simp only [d, ← (hem x hx).1, ← (hem x hx).2]
  have split (j : Fin g) (x : A) :
      (if z x = u j then d x else 0) = mask (u j) x + mask j (x-a) := by
    by_cases hx : x ∈ M
    · have ha : x-a ∉ M := fun h => hs _ h (by simpa using hx)
      simp [mask, hx, ha]
    by_cases ha : x-a ∈ M
    · have ds := step _ ha
      have zs := hz (x-a)
      rw [sub_add_cancel] at ds zs
      have zz : z x = u j ↔ z (x-a) = j := by rw [zs, u.injective.eq_iff]
      simp only [mask, ite_eq_right hx, ite_eq_left ha, zero_add, ds, zz]
    · simp [mask, hx, ha, d, away x hx ha]
  have cancel (j : Fin g) : w (u j) + w j = 0 := by
    have h := sum_congr (s₁ := univ) rfl (fun x _ => split j x)
    rw [sum_add_distrib] at h
    have shift := Equiv.sum_comp (Equiv.subRight a) (mask j)
    change (∑ x, mask j (x-a)) = w j at shift
    rw [shift] at h
    let F := fun x => if z x = u j then f x else 0
    have hd (x : A) : (if z x = u j then d x else 0) = F x - F (p x) := by
      by_cases hx : z x = u j <;> simp [F, d, ← zp x, hx]
    rw [← show (∑ x, if z x = u j then d x else 0) = w (u j) + w j from h]
    simp only [hd, sum_sub_distrib, Equiv.sum_comp p F, sub_self]
  have wk : w k = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : x ∈ M
    · have hn' : z x ≠ k := fun h => absent (mem_image.mpr ⟨x, hx, h⟩)
      simp [mask, hx, hn']
    · simp [mask, hx]
  have wz (j : Fin g) : w j = 0 := by
    apply alongCycle (cyc k j) (fun i => w i = 0) _ wk
    intro i h
    simpa [h] using cancel i
  have dm (x : A) (hx : x ∈ M) : d x = 0 := by
    have h := wz (z x)
    unfold w at h
    rw [sum_eq_single_of_mem x (mem_univ x)] at h
    · simpa [mask, hx] using h
    · intro y _ hy
      by_cases ym : y ∈ M
      · have ne : z y ≠ z x := fun h => hy (hi ym hx h)
        simp [mask, ym, ne]
      · simp [mask, ym]
  have fp (x : A) : f x = f (p x) := by
    apply sub_eq_zero.mp
    by_cases hx : x ∈ M
    · exact dm _ hx
    by_cases ha : x-a ∈ M
    · simpa only [sub_add_cancel, d] using (step _ ha).trans (dm _ ha)
    exact sub_eq_zero.mpr (away x hx ha)
  have same (x y : A) (h : z x = z y) : f x = f y :=
    alongCycle ((he x y).mp h) (fun i => f x = f i) (fun i e => e.trans (fp i)) rfl
  let F (i : Fin g) := if h : ∃ x, z x = i then f h.choose else 0
  have defF (x : A) : F (z x) = f x := by
    have h : ∃ y, z y = z x := ⟨x, rfl⟩
    unfold F
    rw [dite_eq_left h]
    exact same _ _ h.choose_spec
  have link (i : Fin g) (h : i ≠ k) : F i = F (u i) := by
    have hm : i ∈ M.image z := by
      by_contra hn'
      have hi' := mem_sdiff.mpr ⟨mem_univ i, hn'⟩
      rw [hk, mem_singleton] at hi'
      exact h hi'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    rw [← hz, defF, defF]
    exact (hem _ hx).1
  have all (i : Fin g) : F i = F (u i) := by
    by_cases h : i = k
    · subst i
      have zero : ∑ j, (F j - F (u j)) = 0 := by
        rw [sum_sub_distrib, Equiv.sum_comp u F, sub_self]
      rw [sum_eq_single_of_mem k (mem_univ k) (fun j _ hj => sub_eq_zero.mpr (link j hj))] at zero
      exact sub_eq_zero.mp zero
    exact link i h
  intro x y
  rw [← defF x, ← defF y]
  exact alongCycle (cyc _ _) (fun i => F (z x) = F i) (fun i h => h.trans (all i)) rfl

end Fibre
