import Mathlib

theorem Conjectures.LanglandsBridges.CocharacterJetPivots : (by
  classical
  exact
    ∀ (L k I : Type) [AddCommGroup L] [Field k] [Fintype I]
      (Q : L → ℝ) (h : L →+ k) (d : L →+ ℝ)
      (c : I → L) (b : I → L →+ ℤ),
      (∀ r : ℝ, Set.Finite {x : L | Q x ≤ r}) →
      h ≠ 0 →
      (∀ i : I, 0 < Q (c i) ∧ b i (c i) = 2 ∧
        ∀ y : L, Q (y + c i) - Q y = (1 + (b i y : ℝ)) * Q (c i)) →
      ∃ x : L, h x ≠ 0 ∧
        (∀ y : L, h y ≠ 0 → Q x ≤ Q y ∧ (Q y = Q x → d x ≤ d y)) ∧
        (∀ i : I, h (c i) = 0 →
          -1 ≤ b i x ∧ b i x ≤ 1 ∧ (0 < d (c i) → b i x ≤ 0)) ∧
        ∀ j : ℕ, 1 ≤ j →
          let S := {i : I // (j : ℤ) < b i x}
          ∀ (a : S → ℤ) (M : S → S → k),
            (∀ i : S, M i i = h (c i.val) ∨ M i i = -h (c i.val)) →
            (∀ i l : S, i ≠ l → M i l ≠ 0 → a l < a i) →
            Function.Bijective (fun z : S → k => fun i : S =>
              ∑ l : S, M i l * z l)) := by

  classical
  intro L k I _ _ _ Q h d c b hf hn hr
  obtain ⟨v,hv⟩ : ∃ v, h v ≠ 0 := by
    by_contra! hh
    exact hn (by ext x; exact hh x)
  let A := {x | Q x ≤ Q v ∧ h x ≠ 0}
  have fa : A.Finite := (hf _).subset (fun _ h => h.1)
  obtain ⟨u,hu,mu⟩ := Set.exists_min_image A Q fa ⟨v,le_rfl,hv⟩
  let B := {x | Q x = Q u ∧ h x ≠ 0}
  have fb : B.Finite := (hf (Q u)).subset (fun _ h => h.1.le)
  obtain ⟨x,hx,mx⟩ := Set.exists_min_image B d fb ⟨u,rfl,hu.2⟩
  have least (y : L) (hy : h y ≠ 0) : Q x ≤ Q y ∧ (Q y = Q x → d x ≤ d y) := by
    rw [hx.1]
    refine ⟨?_,fun he => mx y ⟨he,hy⟩⟩
    rcases le_total (Q y) (Q v) with hq|hq
    · exact mu y ⟨hq,hy⟩
    · exact hu.1.trans hq
  have bound (i : I) (hi : h (c i) = 0) :
      -1 ≤ b i x ∧ b i x ≤ 1 ∧ (0 < d (c i) → b i x ≤ 0) := by
    obtain ⟨hp,hb,he⟩ := hr i
    have add := least (x + c i) (by simpa [map_add,hi] using hx.2)
    have sub := least (x - c i) (by simpa [map_sub,hi] using hx.2)
    have em := he (x - c i)
    rw [sub_add_cancel, map_sub, hb] at em
    push_cast at em
    have lo : (0:ℝ) ≤ 1 + b i x :=
      nonneg_of_mul_nonneg_left (by rw [← he]; exact sub_nonneg.mpr add.1) hp
    have up : 1 + ((b i x : ℝ) - 2) ≤ 0 :=
      nonpos_of_mul_nonpos_left (by rw [← em]; exact sub_nonpos.mpr sub.1) hp
    have bl : -1 ≤ (b i x : ℝ) := by linarith
    have bu : (b i x : ℝ) ≤ 1 := by linarith
    have bi : b i x ≤ 1 := by exact_mod_cast bu
    refine ⟨by exact_mod_cast bl, bi, ?_⟩
    intro hd
    by_contra! hpos
    have hb1 : b i x = 1 := by omega
    rw [hb1] at em
    norm_num at em
    have hdx := sub.2 (by linarith)
    rw [map_sub] at hdx
    linarith
  refine ⟨x,hx.2,least,bound,?_⟩
  intro j hj S a M hm ht
  let T : Module.End k (S → k) := Matrix.mulVecLin (Matrix.of M)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro z hz
    by_contra hne
    obtain ⟨v,hv⟩ : ∃ v, z v ≠ 0 := by
      by_contra! he
      exact hne (funext he)
    obtain ⟨i,hi,hmin⟩ := Set.exists_min_image {l | z l ≠ 0} a
      (Set.toFinite _) ⟨v,hv⟩
    have eq : (∑ l : S, M i l * z l) = 0 := congrFun hz i
    rw [Finset.sum_eq_single i] at eq
    · have him : h (c i.val) ≠ 0 := by
        intro he
        have := (bound i.val he).2.1
        have := i.property
        omega
      have hd : M i i ≠ 0 := (hm i).elim (fun h => h.symm ▸ him)
        (fun h => h.symm ▸ neg_ne_zero.mpr him)
      exact (mul_ne_zero hd hi) eq
    · intro l _ hli
      by_cases h : z l = 0
      · rw [h, mul_zero]
      · have hz' : M i l = 0 := by
          by_contra hm'
          exact (hmin l h).not_gt (ht i l hli.symm hm')
        rw [hz',zero_mul]
    · simp
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
