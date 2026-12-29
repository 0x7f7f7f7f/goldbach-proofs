import Mathlib

theorem Conjectures.LanglandsBridges.E7EnlargedTorusDegreeOneSection : (by
  classical
  exact
    let I := Fin 7
    let V := I → ℤ
    let e := fun i : I => fun j : I => if i = j then (1 : ℤ) else 0
    let edge := fun i j : I =>
      let p := min i j
      let q := max i j
      (p = 0 ∧ (q = 1 ∨ q = 2 ∨ q = 4)) ∨ (p = 2 ∧ q = 3) ∨
        (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 6)
    let root := fun i j : I => if i = j then (2 : ℤ) else if edge i j then -1 else 0
    let cor := AddSubgroup.closure (Set.range root)
    let T := AddSubgroup.closure
      (Set.range (fun i : I => (root i, (0 : ℤ))) ∪
        ({(0, (2 : ℤ)), (e 6, (1 : ℤ))} : Set (V × ℤ)))
    let P : ↥T →+ V := (AddMonoidHom.fst V ℤ).comp T.subtype
    let D : ↥T →+ ℤ := (AddMonoidHom.snd V ℤ).comp T.subtype
    let h : V := fun _ => 1
    (∀ x : V, (x ∈ cor ↔ Even (x 1 + x 4 + x 6))) ∧
    (∀ x : V × ℤ, (x ∈ T ↔ Even (x.2 - x.1 1 - x.1 4 - x.1 6))) ∧
    (∃ s : V →+ ↥T, P.comp s = AddMonoidHom.id V ∧ D (s h) = 1 ∧
      ∀ x : V, D (s x) = x 1 + x 4 - x 6) ∧
    (∀ s : V →+ ↥T, (P.comp s = AddMonoidHom.id V → Odd (D (s h))))) := by
  classical
  intro I V e edge root cor T P D h
  dsimp only [V,I] at *
  -- Theorem 35.5, lattice and parameter: the parity row is supported on 1,4,6.
  have rp (i : Fin 7) : Even (root i 1 + root i 4 + root i 6) := by
    rw [Int.even_iff]
    fin_cases i <;> simp +decide [root, edge, I, min_def, max_def]
  have hc (x : Fin 7 → ℤ) : x ∈ cor ↔ Even (x 1 + x 4 + x 6) := by
    constructor
    · intro hx
      refine AddSubgroup.closure_induction (p := fun y _ => Even (y 1 + y 4 + y 6))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i,rfl⟩; exact rp i
      · exact ⟨0, by simp⟩
      · intro a b _ _ ha hb
        simp only [Pi.add_apply, Int.even_iff] at *
        omega
      · intro a _ ha
        simp only [Pi.neg_apply, Int.even_iff] at *
        omega
    · rintro ⟨t,ht⟩
      -- Integral coefficients after eliminating the three arms; 2t=x₁+x₄+x₆.
      let a0 := 12*x 0+6*x 1+8*x 2+4*x 3+9*x 4+6*x 5+3*x 6
      let a1 := 6*x 0+3*x 1+4*x 2+2*x 3+4*x 4+3*x 5+x 6+t
      let a2 := 8*x 0+4*x 1+6*x 2+3*x 3+6*x 4+4*x 5+2*x 6
      let a3 := 4*x 0+2*x 1+3*x 2+2*x 3+3*x 4+2*x 5+x 6
      let a4 := 9*x 0+4*x 1+6*x 2+3*x 3+7*x 4+5*x 5+2*x 6+t
      let a5 := 6*x 0+3*x 1+4*x 2+2*x 3+5*x 4+4*x 5+2*x 6
      let a6 := 3*x 0+x 1+2*x 2+x 3+2*x 4+2*x 5+x 6+t
      have hr (i : Fin 7) (z : ℤ) : z • root i ∈ cor :=
        cor.zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) z
      have he : a0 • root 0 + a1 • root 1 + a2 • root 2 + a3 • root 3 +
          a4 • root 4 + a5 • root 5 + a6 • root 6 = x := by
        funext j
        change Fin 7 at j
        fin_cases j <;> simp +decide [I, Pi.add_apply, Pi.smul_apply, root, edge,
          min_def, max_def, a0,a1,a2,a3,a4,a5,a6] <;> omega
      exact he ▸ cor.add_mem (cor.add_mem (cor.add_mem (cor.add_mem (cor.add_mem
        (cor.add_mem (hr 0 a0) (hr 1 a1)) (hr 2 a2)) (hr 3 a3)) (hr 4 a4)) (hr 5 a5)) (hr 6 a6)
  have hT (x : (Fin 7 → ℤ) × ℤ) : x ∈ T ↔ Even (x.2 - x.1 1 - x.1 4 - x.1 6) := by
    constructor
    · intro hx
      refine AddSubgroup.closure_induction
        (p := fun y _ => Even (y.2 - y.1 1 - y.1 4 - y.1 6)) ?_ ?_ ?_ ?_ hx
      · rintro _ (⟨i,rfl⟩ | hmem)
        · obtain ⟨t,ht⟩ := rp i
          refine ⟨-t, ?_⟩
          change 0 - root i 1 - root i 4 - root i 6 = -t + -t
          omega
        · rcases hmem with hmem | hmem
          · rw [hmem]; exact ⟨1, rfl⟩
          · change _ = (e 6, (1 : ℤ)) at hmem
            rw [hmem]; exact ⟨0, rfl⟩
      · exact ⟨0, by simp⟩
      · intro a b _ _ ha hb
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.even_iff] at ha hb ⊢
        omega
      · intro a _ ha
        simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.even_iff] at ha ⊢
        omega
    · intro hx
      have hy : x.1 - x.2 • e 6 ∈ cor := by
        rw [hc]
        obtain ⟨t,ht⟩ := hx
        refine ⟨-t, ?_⟩
        simp +decide [I, Pi.sub_apply, Pi.smul_apply, e]
        omega
      have liftCor (y : Fin 7 → ℤ) (hY : y ∈ cor) : (y,(0 : ℤ)) ∈ T := by
        refine AddSubgroup.closure_induction (p := fun a _ => (a,(0 : ℤ)) ∈ T)
          ?_ T.zero_mem ?_ ?_ hY
        · rintro _ ⟨i,rfl⟩
          exact AddSubgroup.subset_closure (Or.inl ⟨i,rfl⟩)
        · intro a b _ _ ha hb
          simpa using T.add_mem ha hb
        · intro a _ ha
          simpa using T.neg_mem ha
      have h6 : (e 6,(1 : ℤ)) ∈ T := AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
      have he : (x.1 - x.2 • e 6,(0 : ℤ)) + x.2 • (e 6,(1 : ℤ)) = x := by
        apply Prod.ext <;> simp
      exact he ▸ T.add_mem (liftCor _ hy) (T.zsmul_mem h6 x.2)
  refine ⟨hc, hT, ?_, ?_⟩
  · let s : (Fin 7 → ℤ) →+ ↥T :=
      { toFun := fun x => ⟨(x, x 1 + x 4 - x 6), (hT _).mpr ⟨-x 6, by ring⟩⟩
        map_zero' := by apply Subtype.ext; apply Prod.ext <;> simp
        map_add' := by
          intro x y
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · change (x 1 + y 1) + (x 4 + y 4) - (x 6 + y 6) =
              (x 1 + x 4 - x 6) + (y 1 + y 4 - y 6)
            ring }
    exact ⟨s, AddMonoidHom.ext (fun _ => rfl), by change (1 : ℤ) + 1 - 1 = 1; norm_num,
      fun _ => rfl⟩
  · intro s hs
    have hp : (s h).val.1 = h := DFunLike.congr_fun hs h
    have ha := (hT (s h).val).mp (s h).property
    rw [hp, Int.even_iff] at ha
    change ((s h).val.2 - 1 - 1 - 1) % 2 = 0 at ha
    rw [Int.odd_iff]
    change (s h).val.2 % 2 = 1
    omega
