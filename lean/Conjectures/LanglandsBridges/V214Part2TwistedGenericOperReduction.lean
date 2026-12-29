import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.V214Part2TwistedGenericOperReduction : (by
  classical
  exact
    let blocks := ∀ (R : Type) [CommRing R] (a b : R) (n : ℕ),
      let D := fun (x : Fin (n+1) → R) (i : Fin n) =>
        b*x i.castSucc-a*x i.succ
      let K := fun (z : R) (i : Fin (n+1)) => z*b^i.val*a^(n-i.val)
      IsUnit a ∨ IsUnit b →
      Function.Surjective D ∧ (∀ x, D x = 0 ↔ ∃! z, K z = x)
    blocks ∧
    (∀ (E₀ E₁ F₀ F₁ : Type) [AddCommGroup E₀] [AddCommGroup E₁]
      [AddCommGroup F₀] [AddCommGroup F₁] [Module ℂ E₀] [Module ℂ E₁]
      [Module ℂ F₀] [Module ℂ F₁]
      (d : E₀ →ₗ[ℂ] E₁) (e : F₀ →ₗ[ℂ] F₁)
      (u : E₀ →ₗ[ℂ] F₀) (v : E₁ →ₗ[ℂ] F₁)
      (X Y J : Type) [TopologicalSpace X] [TopologicalSpace Y] [Finite J]
      (forget : Y → X) (good : Set X) (bad : J → Set X)
      (dim : Set X → ℤ) (g m : ℤ) (r t : J → ℤ)
      (l : J → ℕ)
      (rank degree sect : ∀ i, Fin (l i) → ℤ),
      2 ≤ g → (∀ i, 0 < r i) →
      (∀ i j, 0 ≤ degree i j ∧ 0 < rank i j ∧
        sect i j ≤ (degree i j / rank i j)*rank i j) →
      (∀ i, ∑ j, degree i j = t i) →
      (∀ i, dim (bad i) ≤ m-(g-1)*r i-t i+∑ j, sect i j) →
      (∀ A B, A ⊆ B → dim A ≤ dim B) →
      IsIrreducible good → (∀ i, IsClosed (bad i)) →
      (∀ x, x ∈ good ∨ ∃ i, x ∈ bad i) →
      (∀ x : X, ∃ S : Set X, x ∈ S ∧ IsIrreducible S ∧ m ≤ dim S) →
      IsClosedMap forget →
      e.comp u = v.comp d →
      (blocks → Function.Surjective u ∧
        LinearMap.ker v ≤ Submodule.map d (LinearMap.ker u)) →
      ((∀ y ∈ LinearMap.ker e, ∃ x ∈ LinearMap.ker d, u x = y) →
        (interior (Set.range forget)).Nonempty) →
      (∀ y ∈ LinearMap.ker e, ∃ x ∈ LinearMap.ker d, u x = y) ∧
        Dense good ∧ Function.Surjective forget) ∧
    ∀ (I X A : Type) [Finite I] [Group A] [MulAction A I]
      (z : I → X → ℂ),
      let active := {i : I | ∃ x, z i x ≠ 0}
      (∀ a : A, ∀ i ∈ active, a • i ∈ active) →
      (∀ i ∈ active, Set.Finite {x | z i x = 0}) →
      (∀ J : Set I, J ≠ Set.univ → (∀ a : A, ∀ i ∈ J, a • i ∈ J) →
        ∃ i ∈ active, i ∉ J) →
      active = Set.univ ∧ Set.Finite {x | ∃ i, z i x = 0}) := by
  classical
  intro blocks
  have hB : blocks := by
    intro R _ a b n D K hu
    have hk (z : R) : D (K z) = 0 := by
      funext i
      change b * (z*b^i.castSucc.val*a^(n-i.castSucc.val)) -
        a * (z*b^i.succ.val*a^(n-i.succ.val)) = 0
      rw [Fin.val_castSucc,Fin.val_succ,show n-i.val = n-(i.val+1)+1 by omega,
        pow_succ a, pow_succ b]
      ring
    refine ⟨?_, fun x => ⟨fun hx => ?_, fun h => ?_⟩⟩
    · intro y
      rcases hu with ⟨u,rfl⟩|⟨u,rfl⟩
      · let x : Fin (n+1) → R := Fin.induction (motive := fun _ => R) 0
          (fun i r => ↑u⁻¹ * (b*r - y i))
        refine ⟨x, ?_⟩
        funext i
        change b*x i.castSucc - ↑u*x i.succ = y i
        have h : x i.succ = ↑u⁻¹ * (b*x i.castSucc-y i) := by simp [x]
        rw [h, Units.mul_inv_cancel_left]
        abel
      · let x : Fin (n+1) → R := Fin.reverseInduction (motive := fun _ => R) 0
          (fun i r => ↑u⁻¹ * (y i + a*r))
        refine ⟨x, ?_⟩
        funext i
        change ↑u*x i.castSucc - a*x i.succ = y i
        have h : x i.castSucc = ↑u⁻¹ * (y i+a*x i.succ) := by simp [x]
        rw [h, Units.mul_inv_cancel_left]
        abel
    · have ht (z : R) (i : Fin n) :
          b*(K z i.castSucc - x i.castSucc) = a*(K z i.succ-x i.succ) := by
        have e := congrFun (hk z) i
        have e' := congrFun hx i
        simp only [D,Pi.zero_apply] at e e'
        linear_combination e - e'
      rcases hu with ha|hb
      · obtain ⟨u, hu⟩ := ha.pow n
        let z : R := ↑u⁻¹*x 0
        have h0 (t : R) : K t 0 = a^n * t := by simp [K,mul_comm]
        have hz : K z 0 = x 0 := by rw [h0,←hu]; exact u.mul_inv_cancel_left _
        refine ⟨z, ?_, ?_⟩
        · funext i
          induction i using Fin.induction with
          | zero => exact hz
          | succ i ih =>
            have h := ht z i
            rw [ih,sub_self,mul_zero] at h
            exact sub_eq_zero.mp (ha.mul_right_inj.mp (h.symm.trans (mul_zero a).symm))
        · intro t ht'
          apply (ha.pow n).mul_right_inj.mp
          rw [←h0,←h0,ht',hz]
      · obtain ⟨u, hu⟩ := hb.pow n
        let z : R := ↑u⁻¹*x (Fin.last n)
        have h0 (t : R) : K t (Fin.last n) = b^n * t := by simp [K,mul_comm]
        have hz : K z (Fin.last n) = x (Fin.last n) := by
          rw [h0,←hu]; exact u.mul_inv_cancel_left _
        refine ⟨z, ?_, ?_⟩
        · funext i
          induction i using Fin.reverseInduction with
          | last => exact hz
          | cast i ih =>
            have h := ht z i
            rw [ih,sub_self,mul_zero] at h
            exact sub_eq_zero.mp (hb.mul_right_inj.mp (h.trans (mul_zero b).symm))
        · intro t ht'
          apply (hb.pow n).mul_right_inj.mp
          rw [←h0,←h0,ht',hz]
    · obtain ⟨z,rfl,_⟩ := h
      exact hk z
  refine ⟨hB, ?_, ?_⟩
  · intro E₀ E₁ F₀ F₁ _ _ _ _ _ _ _ _ d e u v X Y J _ _ _ forget good bad dim g m
      r t l rank degree sect hg hr hds ht hdim hmono hir hc hcover hloc hclosed hsq
      hcan hint
    have lift : ∀ y ∈ LinearMap.ker e, ∃ x ∈ LinearMap.ker d, u x = y := by
      intro y hy
      obtain ⟨z,rfl⟩ := (hcan hB).1 y
      have hz : d z ∈ LinearMap.ker v := by
        rw [LinearMap.mem_ker, ←LinearMap.comp_apply, ←hsq,LinearMap.comp_apply]
        exact hy
      obtain ⟨w,hw,he⟩ := (hcan hB).2 hz
      exact ⟨z-w, LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self]), by
        rw [map_sub,LinearMap.mem_ker.mp hw,sub_zero]⟩
    have dense : Dense good := by
      intro x
      rw [mem_closure_iff]
      intro V hv hxv
      obtain ⟨S,hx,hs,hm⟩ := hloc x
      have avoid (i : J) : (S ∩ (bad i)ᶜ).Nonempty := by
        by_contra hn
        have hsub : S ⊆ bad i := fun y hy => by by_contra hh; exact hn ⟨y,hy,hh⟩
        have hsum : ∑ j, sect i j ≤ t i := by
          rw [← ht]
          exact Finset.sum_le_sum (fun j _ => (hds i j).2.2.trans
            (Int.ediv_mul_le _ (hds i j).2.1.ne'))
        have hpos := mul_pos (show 0 < g-1 by omega) (hr i)
        linarith only [hpos,hsum,hmono S (bad i) hsub,hm,hdim i]
      letI := Fintype.ofFinite J
      have go (A : Finset J) :
          ∃ z ∈ S, z ∈ V ∧ ∀ i ∈ A, z ∉ bad i := by
        induction A using Finset.induction_on with
        | empty => exact ⟨x,hx,hxv,by simp⟩
        | @insert i A hi ih =>
          obtain ⟨z,hz,hzv,hb⟩ := ih
          let W := V ∩ (⋃ j ∈ A, bad j)ᶜ
          have hw : IsOpen W := hv.inter (isClosed_biUnion_finset (fun j _ => hc j)).isOpen_compl
          have hzw : z ∈ W := ⟨hzv,by simpa using hb⟩
          obtain ⟨w,hw1,hw2,hw3⟩ := hs.2 W (bad i)ᶜ hw (hc i).isOpen_compl
            ⟨z,hz,hzw⟩ (avoid i)
          have hn : ∀ j ∈ A, w ∉ bad j := by simpa using hw2.2
          exact ⟨w,hw1,hw2.1,by simpa using And.intro (show w ∉ bad i from hw3) hn⟩
      obtain ⟨z,_,hz,hb⟩ := go Finset.univ
      exact ⟨z,hz,(hcover z).resolve_right (by rintro ⟨i,hi⟩; exact hb i (Finset.mem_univ i) hi)⟩
    refine ⟨lift,dense,?_⟩
    have hc' := hclosed _ isClosed_univ
    rw [Set.image_univ] at hc'
    have hu := hir.closure
    rw [dense.closure_eq] at hu
    intro x
    change x ∈ Set.range forget
    by_contra hn
    obtain ⟨y,hy⟩ := hint lift
    obtain ⟨w,_,hw,hw'⟩ := hu.2 (interior (Set.range forget)) (Set.range forget)ᶜ
      isOpen_interior hc'.isOpen_compl ⟨y,Set.mem_univ _,hy⟩ ⟨x,Set.mem_univ _,hn⟩
    exact hw' (interior_subset hw)
  · intro I X A _ _ _ z active h hfin hforce
    have he : active = Set.univ := by
      by_contra hn
      obtain ⟨i,hi,hni⟩ := hforce active hn h
      exact hni hi
    refine ⟨he, ?_⟩
    have hh := Set.finite_iUnion (fun i => hfin i (by rw [he];trivial))
    simpa only [Set.setOf_exists] using hh
