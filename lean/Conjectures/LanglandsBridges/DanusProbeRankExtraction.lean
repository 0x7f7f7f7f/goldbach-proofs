import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.LanglandsBridges.DanusProbeRankExtraction : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (D : Submodule k V) (f : I → Module.Dual k V) (A : Set I) (s₀ : Finset I),
      (∀ x ∈ D, x ≠ 0 → ∃ i ∈ A, f i x ≠ 0) →
      Function.Surjective (fun x : D => fun i : s₀ => f i.val x.val) →
      ∃ s : Finset I, s₀ ⊆ s ∧ (∀ i ∈ s, i ∉ s₀ → i ∈ A) ∧ s.card = Module.finrank k D ∧
        Function.Bijective (fun x : D => fun i : s => f i.val x.val)) := by
  classical
  intro k V I _ _ _ _ D f A s₀ detect h₀
  let e (s : Finset I) : ↥D →ₗ[k] (↥s → k) :=
    { toFun := fun x i => f i.val x.val
      map_add' := by
        intro x y
        funext i
        exact map_add (f i.val) x.val y.val
      map_smul' := by
        intro a x
        funext i
        exact map_smul (f i.val) a x.val }
  have dim (s : Finset I) (hs : Function.Surjective (e s)) :
      s.card ≤ Module.finrank k D := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_surjective hs
  have step (s : Finset I) (hs : Function.Surjective (e s))
      (small : s.card < Module.finrank k D) :
      ∃ i ∈ A, i ∉ s ∧ Function.Surjective (e (insert i s)) := by
    have ex : ∃ x : D, x.val ≠ 0 ∧ e s x = 0 := by
      by_contra! no
      have inj : Function.Injective (e s) := by
        intro x y eq
        by_contra ne
        exact no (x-y) (fun h => ne (sub_eq_zero.mp (Submodule.coe_eq_zero.mp h)))
          (by rw [map_sub,eq,sub_self])
      have de := (LinearEquiv.ofBijective (e s) ⟨inj,hs⟩).finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at de
      omega
    obtain ⟨x,hx,ex⟩ := ex
    obtain ⟨i,hi,hn⟩ := detect x.val x.property hx
    have zero (j : I) (hj : j ∈ s) : f j x.val = 0 := congrFun ex ⟨j,hj⟩
    refine ⟨i,hi,fun h => hn (zero i h),?_⟩
    intro u
    obtain ⟨y,hy⟩ := hs (fun j => u ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
    let c := (u ⟨i, Finset.mem_insert_self _ _⟩ - f i y.val) / f i x.val
    refine ⟨y + c • x, ?_⟩
    funext j
    change f j.val (y.val + c • x.val) = u j
    rw [map_add,map_smul,smul_eq_mul]
    rcases j with ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hmem
    · dsimp only [c]
      rw [div_mul_cancel₀ _ hn]
      exact add_sub_cancel _ _
    · change f j y.val + c * f j x.val = _
      rw [zero j hmem,mul_zero,add_zero]
      exact congrFun hy ⟨j,hmem⟩
  have build (n : ℕ) (s : Finset I) (hs : Function.Surjective (e s))
      (hd : s.card + n = Module.finrank k D) :
      ∃ t : Finset I, s ⊆ t ∧ (∀ i ∈ t, i ∉ s → i ∈ A) ∧
        t.card = Module.finrank k D ∧ Function.Bijective (e t) := by
    induction n generalizing s with
    | zero =>
      have he : s.card = Module.finrank k D := hd
      have eq : Module.finrank k D = Module.finrank k (↥s → k) := by
        rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,he]
      exact ⟨s,Finset.Subset.refl s,fun _ h nh => (nh h).elim,he,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hs,hs⟩
    | succ n ih =>
      obtain ⟨i,hi,ni,si⟩ := step s hs (by omega)
      obtain ⟨t,sub,ok,card,bij⟩ := ih (insert i s) si
        (by rw [Finset.card_insert_of_notMem ni];omega)
      refine ⟨t,(Finset.subset_insert _ _).trans sub,?_,card,bij⟩
      intro j hj nj
      by_cases eq : j = i
      · exact eq.symm ▸ hi
      · exact ok j hj (by simp [eq,nj])
  exact build (Module.finrank k D - s₀.card) s₀ h₀ (Nat.add_sub_of_le (dim s₀ h₀))
