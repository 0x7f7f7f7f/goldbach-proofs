import Mathlib
namespace MinimalOb
theorem least {n : ℕ} (P : (Fin n → ℕ) → Prop) (d : Fin n → ℕ) (hd : P d) :
    ∃ x, x ≤ d ∧ P x ∧ ∀ z, z ≤ x → P z → x ≤ z := by
  classical
  let Q := fun t : ℕ => ∃ x, x ≤ d ∧ P x ∧ (∑ k, x k) = t
  have hh : ∃ t, Q t := ⟨_,d,le_rfl,hd,rfl⟩
  obtain ⟨x,hx,hp,he⟩ := Nat.find_spec hh
  refine ⟨x,hx,hp,fun z hz hq i => ?_⟩
  have hm := Nat.find_min' hh (m := ∑ k, z k) ⟨z,hz.trans hx,hq,rfl⟩
  have hl : ∀ k ∈ Finset.univ, z k ≤ x k := fun k _ => hz k
  have eq := (Finset.sum_eq_sum_iff_of_le hl).mp
    (le_antisymm (Finset.sum_le_sum hl) (he.trans_le hm))
  exact (eq i (Finset.mem_univ _)).symm.le
end MinimalOb
namespace Tiny
theorem size {n s : ℕ} (w : Fin s → Fin n → ℕ) (c : Fin s → ℕ) (y : Fin n → ℕ)
    (hy : ∃ j, c j < ∑ k, w j k * y k)
    (hm : ∀ z : Fin n → ℕ, z ≤ y → (∃ j, c j < ∑ k, w j k * z k) → y ≤ z) :
    ∃ j, c j < (∑ k, w j k * y k) ∧ (∑ k, y k) ≤ c j + 1 := by
  classical
  obtain ⟨j,hj⟩ := hy
  refine ⟨j,hj,?_⟩
  let z (i k : Fin n) := y k - if k = i then 1 else 0
  have lim (i : Fin n) (hi : y i ≠ 0) : (∑ k, w j k * z i k) ≤ c j := by
    by_contra! h
    have h' := hm (z i) (fun k => Nat.sub_le _ _) ⟨j,h⟩ i
    simp [z] at h'
    omega
  have hw (k : Fin n) (hk : y k ≠ 0) : 1 ≤ w j k := by
    by_contra! h
    have he : (∑ l, w j l * y l) = ∑ l, w j l * z k l := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hel : l = k
      · subst l
        simp [show w j k = 0 by omega]
      simp [z,hel]
    rw [he] at hj
    exact (lim k hk).not_gt hj
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ k, w j k * y k) ≠ 0 by omega)
  have hyi : y i ≠ 0 := fun h => hi (by rw [h,mul_zero])
  have le : (∑ k, z i k) ≤ ∑ k, w j k * z i k := by
    apply Finset.sum_le_sum
    intro k _
    by_cases h : y k = 0
    · simp [z,h]
    exact Nat.le_mul_of_pos_left _ (hw k h)
  have he : (∑ k, y k) = ∑ k, (z i k + if k = i then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k = i
    · subst k
      simp [z]
      omega
    simp [z,h]
  rw [he, Finset.sum_add_distrib]
  simpa using Nat.add_le_add_right (le.trans (lim i hyi)) 1
end Tiny

theorem Conjectures.LanglandsBridges.MinimalThresholdObstructions : (by
  classical
  exact
    ∀ (n r s : ℕ) (w : Fin r → Fin s → Fin n → ℕ) (c : Fin r → Fin s → ℕ),
      let bad := fun (i : Fin r) (x : Fin n → ℕ) =>
        ∃ j : Fin s, c i j < ∑ k : Fin n, w i j k * x k
      let candidate := fun x : Fin n → ℕ =>
        ∃ y : Fin r → Fin n → ℕ,
          (∀ i : Fin r,
            (∃ j : Fin s, c i j < (∑ k : Fin n, w i j k * y i k) ∧
              (∑ k : Fin n, y i k) ≤ c i j + 1) ∧
            (∀ z : Fin n → ℕ, z ≤ y i → bad i z → y i ≤ z)) ∧
          (∀ k : Fin n, x k = Finset.univ.sup (fun i : Fin r => y i k))
      ∀ d : Fin n → ℕ,
        ((∀ i : Fin r, bad i d) ↔
          (∃ x : Fin n → ℕ, x ≤ d ∧ candidate x ∧
            ∀ z : Fin n → ℕ, z ≤ x → candidate z → x ≤ z))) := by
  classical
  intro n r s w c bad candidate d
  constructor
  · intro hd
    choose y hy hp hm using fun i => MinimalOb.least (bad i) d (hd i)
    let u := fun k => Finset.univ.sup (fun i : Fin r => y i k)
    have hu : u ≤ d := fun k => Finset.sup_le fun i _ => hy i k
    have hc : candidate u := ⟨y, fun i =>
      ⟨Tiny.size (w i) (c i) (y i) (hp i) (hm i),hm i⟩,fun _ => rfl⟩
    obtain ⟨x,hx,hp',hm'⟩ := MinimalOb.least candidate u hc
    exact ⟨x,hx.trans hu,hp',hm'⟩
  · rintro ⟨x,hx,⟨y,hp,he⟩,_⟩ i
    obtain ⟨j,hj,_⟩ := (hp i).1
    refine ⟨j,hj.trans_le (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ ?_)⟩
    apply le_trans _ (hx k)
    rw [he k]
    exact Finset.le_sup (f := fun i => y i k) (Finset.mem_univ i)
