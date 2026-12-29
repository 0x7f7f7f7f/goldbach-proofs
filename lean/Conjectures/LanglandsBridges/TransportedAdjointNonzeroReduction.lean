import Mathlib

theorem Conjectures.LanglandsBridges.TransportedAdjointNonzeroReduction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let I := Fin 8
      let V := I → ℤ
      let e := fun i j : I => if i = j then (1 : ℤ) else 0
      let norm := fun b : V => (∑ i, b i * b i) -
        b 0*b 1 - b 0*b 2 - b 2*b 3 - b 0*b 4 -
        b 4*b 5 - b 5*b 6 - b 6*b 7
      (∀ (S : Finset I) (P : Finset V), S.Nonempty →
        (∀ b : V, (b ∈ P ↔ norm b = 1 ∧ (∀ i, 0 ≤ b i) ∧
          (∀ i : I, (i ∉ S → b i = 0)))) →
        let root := fun a : V => a ∈ P ∨ -a ∈ P
        let top := fun a : V => a ∈ P ∧ ∀ b ∈ P, (a ≤ b → b = a)
        let leading := fun (x : V → k) =>
          (∀ a : V, (-a ∉ P → x a = 0)) ∧
          (∀ i ∈ S, x (-e i) ≠ 0)
        ∀ (x y : V → k) (w : V ≃ₗ[ℤ] V) (z : V → k) (d : I → ℕ),
          leading x → (∀ a, (top a → y a ≠ 0)) →
          (∀ a, (root (w a) ↔ root a)) →
          let h := fun a : V => ∑ i, (d i : ℤ) * a i
          let constant := fun a => x (w.symm a)
          let first := fun a : V =>
            y (w.symm a) + ∑ b ∈ P, z b * x (w.symm (a-b))
          ∃ a : V, root a ∧
            ((0 ≤ h a ∧ constant a ≠ 0) ∨ (1 ≤ h a ∧ first a ≠ 0))) ∧
      (∀ (L : Type) [Field L] (ι : PowerSeries k →+* L),
        Function.Injective ι →
        let J := Fin 248
        ∀ (A : Matrix J J (PowerSeries k)) (B G H : Matrix J J L)
          (height : J → ℤ),
          (∀ i, -29 ≤ height i ∧ height i ≤ 29) →
          (∀ i j, (B i j ≠ 0 → height i < height j)) →
          G * H = 1 → H * G = 1 → A.map ι = G * B * H →
          (A.map (fun z => PowerSeries.coeff 0 z)) ^ 59 = 0)) := by
  classical
  intro k _ _ _ I V e norm
  constructor
  · intro S P hSne hP root top leading x y w z d hlead hy hw h constant first
    have hnorm0 : norm 0 = 0 := by
      change (∑ _i : I, (0 : ℤ) * 0) - 0 * 0 - 0 * 0 - 0 * 0 - 0 * 0 - 0 * 0 - 0 * 0 - 0 * 0 = 0
      simp
    have h0notP : (0 : V) ∉ P := by
      intro h0
      have := ((hP 0).mp h0).1
      rw [hnorm0] at this
      omega
    have he_mem : ∀ i ∈ S, e i ∈ P := by
      intro i hiS
      rw [hP]
      refine ⟨?_, ?_, ?_⟩
      · fin_cases i <;> (dsimp only [norm, e]; decide)
      · intro j
        dsimp only [e]
        split_ifs <;> omega
      · intro j hj
        dsimp only [e]
        have hne : i ≠ j := fun hEq => hj (hEq ▸ hiS)
        simp [hne]
    have hh_add : ∀ a b : V, h (a + b) = h a + h b := by
      intro a b
      dsimp only [h]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (d i : ℤ) * (a i + b i) = (d i : ℤ) * a i + (d i : ℤ) * b i
      ring
    have hh_neg : ∀ a : V, h (-a) = -h a := by
      intro a
      dsimp only [h]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (d i : ℤ) * (-a i) = -((d i : ℤ) * a i)
      ring
    have hh_smul : ∀ (c : ℤ) (a : V), h (c • a) = c * h a := by
      intro c a
      dsimp only [h]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (d i : ℤ) * (c * a i) = c * ((d i : ℤ) * a i)
      ring
    have hh_sum : ∀ {α : Type} (s : Finset α) (f : α → V),
        h (∑ i ∈ s, f i) = ∑ i ∈ s, h (f i) := by
      intro α s f
      induction s using Finset.induction_on with
      | empty =>
        change (∑ i : I, (d i : ℤ) * (0 : ℤ)) = 0
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hh_add, ih]
    by_cases hcase : ∃ i ∈ S, 0 ≤ h (w (-e i))
    · rcases hcase with ⟨i, hiS, hhi⟩
      refine ⟨w (-e i), ?_, Or.inl ⟨hhi, ?_⟩⟩
      · rw [hw]
        right
        simpa using he_mem i hiS
      · dsimp only [constant]
        rw [w.symm_apply_apply]
        exact hlead.2 i hiS
    · push Not at hcase
      have hhe_pos : ∀ i ∈ S, 1 ≤ h (w (e i)) := by
        intro i hiS
        have hlt := hcase i hiS
        rw [map_neg, hh_neg] at hlt
        omega
      have hPne : P.Nonempty := by
        rcases hSne with ⟨i0, hi0⟩
        exact ⟨e i0, he_mem i0 hi0⟩
      obtain ⟨u, huP, humax⟩ := P.exists_max_image (fun b : V => ∑ i : I, b i) hPne
      have hutop : top u := by
        refine ⟨huP, fun b hbP hub => ?_⟩
        have hle_sum : (∑ i : I, b i) ≤ ∑ i : I, u i := humax b hbP
        have hge_sum : (∑ i : I, u i) ≤ ∑ i : I, b i :=
          Finset.sum_le_sum fun i _ => hub i
        have heq_sum : (∑ i : I, u i) = ∑ i : I, b i := le_antisymm hge_sum hle_sum
        have heq_all : ∀ i ∈ (Finset.univ : Finset I), u i = b i :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ => hub i)).mp heq_sum
        ext i
        exact (heq_all i (Finset.mem_univ i)).symm
      have hu_decomp : u = ∑ i ∈ S, u i • e i := by
        ext j
        rw [Finset.sum_apply]
        by_cases hjS : j ∈ S
        · rw [Finset.sum_eq_single j]
          · simp [e]
          · intro i _ hij
            change u i * e i j = 0
            dsimp only [e]
            simp [hij]
          · intro hnot
            exact absurd hjS hnot
        · rw [((hP u).mp huP).2.2 j hjS]
          symm
          refine Finset.sum_eq_zero fun i hiS => ?_
          have hij : i ≠ j := fun hEq => hjS (hEq ▸ hiS)
          change u i * e i j = 0
          dsimp only [e]
          simp [hij]
      have hu_ne0 : u ≠ 0 := fun h0 => h0notP (h0 ▸ huP)
      have hu_ex_pos : ∃ i ∈ S, 1 ≤ u i := by
        by_contra hall
        push Not at hall
        apply hu_ne0
        ext i
        have hnn : 0 ≤ u i := ((hP u).mp huP).2.1 i
        by_cases hiS : i ∈ S
        · have := hall i hiS
          change u i = 0
          omega
        · exact ((hP u).mp huP).2.2 i hiS
      have hhwu : 1 ≤ h (w u) := by
        have hwu : w u = ∑ i ∈ S, u i • w (e i) := by
          conv_lhs => rw [hu_decomp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul w (u i) (e i)
        rw [hwu, hh_sum]
        have hterms : ∀ i ∈ S, 0 ≤ h (u i • w (e i)) := by
          intro i hiS
          rw [hh_smul]
          have h1 : 0 ≤ u i := ((hP u).mp huP).2.1 i
          have h2 : 1 ≤ h (w (e i)) := hhe_pos i hiS
          nlinarith
        rcases hu_ex_pos with ⟨i0, hi0S, hui0⟩
        have hsingle : 1 ≤ h (u i0 • w (e i0)) := by
          rw [hh_smul]
          have h2 : 1 ≤ h (w (e i0)) := hhe_pos i0 hi0S
          nlinarith
        have hle := Finset.single_le_sum hterms hi0S
        omega
      have hsum_zero : (∑ b ∈ P, z b * x (w.symm (w u - b))) = 0 := by
        refine Finset.sum_eq_zero fun b hbP => ?_
        have hxz : x (w.symm (w u - b)) = 0 := by
          apply hlead.1
          intro hnegP
          let v : V := w.symm b
          have hv_root : root v := by
            rw [← hw v]
            dsimp only [v]
            rw [w.apply_symm_apply]
            exact Or.inl hbP
          have hsub : -(w.symm (w u - b)) = v - u := by
            rw [map_sub, w.symm_apply_apply]
            abel
          rw [hsub] at hnegP
          have hv_ge_u : u ≤ v := by
            intro i
            have hnn : 0 ≤ (v - u) i := ((hP (v - u)).mp hnegP).2.1 i
            change 0 ≤ v i - u i at hnn
            change u i ≤ v i
            omega
          have hv_ne_u : v ≠ u := by
            intro hEq
            rw [hEq, sub_self] at hnegP
            exact h0notP hnegP
          rcases hv_root with hvP | hnegvP
          · exact hv_ne_u (hutop.2 v hvP hv_ge_u)
          · have hv_eq0 : v = 0 := by
              ext i
              have h1 : 0 ≤ u i := ((hP u).mp huP).2.1 i
              have h2 : u i ≤ v i := hv_ge_u i
              have h3 : 0 ≤ (-v) i := ((hP (-v)).mp hnegvP).2.1 i
              change 0 ≤ -v i at h3
              change v i = 0
              omega
            rw [hv_eq0, neg_zero] at hnegvP
            exact h0notP hnegvP
        rw [hxz, mul_zero]
      refine ⟨w u, (hw u).mpr (Or.inl huP), Or.inr ⟨hhwu, ?_⟩⟩
      dsimp only [first]
      rw [w.symm_apply_apply, hsum_zero, add_zero]
      exact hy u hutop
  · intro L _ ι hι J A B G H height hht hB hGH hHG hconj
    have hBpow : ∀ (m : ℕ) (i j : J), (B ^ m) i j ≠ 0 → height i + (m : ℤ) ≤ height j := by
      intro m
      induction m with
      | zero =>
        intro i j hij
        rw [pow_zero] at hij
        by_cases hEq : i = j
        · subst hEq
          omega
        · exfalso
          exact hij (Matrix.one_apply_ne hEq)
      | succ m ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply] at hij
        obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
        have h1 : (B ^ m) i l ≠ 0 := left_ne_zero_of_mul hl
        have h2 : B l j ≠ 0 := right_ne_zero_of_mul hl
        have hih := ih i l h1
        have hstep := hB l j h2
        omega
    have hB59 : B ^ 59 = 0 := by
      ext i j
      by_contra hne
      have h1 := hBpow 59 i j hne
      have hi := hht i
      have hj := hht j
      omega
    have hconj_pow : ∀ m : ℕ, (A ^ m).map ι = G * B ^ m * H := by
      intro m
      induction m with
      | zero =>
        simp [hGH]
      | succ m ih =>
        rw [pow_succ, pow_succ, Matrix.map_mul, ih, hconj]
        calc
          G * B ^ m * H * (G * B * H)
              = G * B ^ m * (H * G) * B * H := by simp only [Matrix.mul_assoc]
          _ = G * B ^ m * 1 * B * H := by rw [hHG]
          _ = G * (B ^ m * B) * H := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hA59 : A ^ 59 = 0 := by
      have hmap0 : (A ^ 59).map ι = 0 := by
        rw [hconj_pow 59, hB59, Matrix.mul_zero, Matrix.zero_mul]
      funext i j
      apply hι
      have := congrFun (congrFun hmap0 i) j
      simpa using this
    have hcoeff_pow : ∀ m : ℕ,
        (A.map (PowerSeries.constantCoeff : PowerSeries k →+* k)) ^ m =
          (A ^ m).map (PowerSeries.constantCoeff : PowerSeries k →+* k) := by
      intro m
      induction m with
      | zero =>
        funext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
    have h0 : (fun z : PowerSeries k => PowerSeries.coeff 0 z) =
        (PowerSeries.constantCoeff : PowerSeries k →+* k) :=
      PowerSeries.coeff_zero_eq_constantCoeff
    rw [h0, hcoeff_pow 59, hA59]
    funext i j
    simp
