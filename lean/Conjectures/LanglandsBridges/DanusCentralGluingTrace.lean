import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralGluingTrace : (by
  classical
  exact
    ∀ (k Y I : Type) [Field k] [CharZero k] [Fintype Y] [Fintype I]
      (J : I → Type) [∀ i, Nonempty (J i)] (t : Y → ∀ i, J i → kˣ)
      (U : Y → I → Submodule k (k × k)) (F : Y → Finset I → k) (π : Equiv.Perm Y) (c : k),
      let S := Finset.univ.filter (fun y => π y = y)
      let W := fun y => ∑ s : Finset I, (-1:k)^s.card * F y s
      let M : Matrix Y Y k := fun x y => if x = π y then W y else 0
      S.Nonempty → c ≠ 0 →
      (∀ y, π y = y → W y = c) →
      (∀ y i x, (x ∈ U y i ↔ (∀ j, x.1 = (t y i j).val * x.2))) →
      (∀ y i, U y i = ⊥ → ∀ s : Finset I, F y (insert i s) = F y s) →
      (∀ y, W y ≠ 0 → ∃ a : I → kˣ, ∀ i j, t y i j = a i) ∧
        M.trace = (S.card:k) * c ∧ M.trace ≠ 0) := by
  classical
  intro k Y I _ _ _ _ J ne t U F π c S W M hs hc fix desc vanish
  have tr : M.trace = (S.card : k) * c := by
    change (∑ y, if y = π y then W y else 0) = _
    rw [← Finset.sum_filter]
    have eq : (Finset.univ.filter fun y => y = π y) = S := by
      ext y
      simp [S,eq_comm]
    rw [eq]
    trans ∑ _y ∈ S, c
    · exact Finset.sum_congr rfl fun y m => fix y (Finset.mem_filter.mp m).2
    · simp
  refine ⟨?_,tr,by rw [tr]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne') hc⟩
  intro y nz
  let j : ∀ i, J i := fun i => Classical.choice (ne i)
  refine ⟨fun i => t y i (j i),?_⟩
  intro i a
  by_contra bad
  have zero : U y i = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have q := (desc y i x).mp hx
    have h : x.2 = 0 := by
      by_contra v
      exact bad (Units.ext (mul_right_cancel₀ v ((q a).symm.trans (q (j i)))))
    have r : x.1 = 0 := by rw [q a,h,mul_zero]
    rw [show x = 0 from Prod.ext r h]
    exact Submodule.zero_mem _
  have inv := vanish y i zero
  apply nz
  let flip := fun s : Finset I => if i ∈ s then s.erase i else insert i s
  refine Finset.sum_ninvolution flip ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro s
    by_cases u : i ∈ s
    · have e := inv (s.erase i)
      rw [Finset.insert_erase u] at e
      rw [show flip s = s.erase i from ite_eq_left u,← e,← Finset.card_erase_add_one u,pow_succ]
      ring
    · rw [show flip s = insert i s from ite_eq_right u,inv,Finset.card_insert_of_notMem u,pow_succ]
      ring
  · intro s _ h
    by_cases u : i ∈ s
    · have v : i ∈ flip s := h.symm ▸ u
      simp [flip,u] at v
    · apply u
      rw [← h]
      simp [flip,u]
  · intro s
    by_cases u : i ∈ s
    · simp [flip,u,Finset.insert_erase u]
    · simp [flip,u]
