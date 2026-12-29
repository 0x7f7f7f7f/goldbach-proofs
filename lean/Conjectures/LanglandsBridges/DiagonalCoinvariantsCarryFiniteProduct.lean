import Mathlib

private theorem groupProd (g n h : ℕ) (deg : Fin h → ℕ) (I D : Finset (Fin h))
    (hd : ∀ j, 1 ≤ deg j ∧ deg j ≤ n) (F : ℕ → Polynomial ℕ) :
    (∏ j : (Fin (g-1) × Fin h) ⊕ ↥I,
      if Sum.elim Prod.snd Subtype.val j ∈ D then 1
      else F (deg (Sum.elim Prod.snd Subtype.val j))) =
    ∏ a ∈ Finset.Icc 1 n, F a ^ ((g-1) *
      (Finset.univ.filter fun j => deg j = a ∧ j ∉ D).card +
      (I.filter fun j => deg j = a ∧ j ∉ D).card) := by
  let v := fun j : Fin h => if j ∈ D then 1 else F (deg j)
  have fibers (s : Finset (Fin h)) :
      (∏ j ∈ s, v j) = ∏ a ∈ Finset.Icc 1 n,
        F a ^ (s.filter fun j => deg j = a ∧ j ∉ D).card := by
    have hm : ∀ j ∈ s.filter (fun j => j ∉ D), deg j ∈ Finset.Icc 1 n :=
      fun j _ => Finset.mem_Icc.mpr (hd j)
    calc
      (∏ j ∈ s, v j) = ∏ j ∈ s.filter (fun j => j ∉ D), F (deg j) := by
        rw [Finset.prod_filter]
        simp [v]
      _ = _ := by
        rw [← Finset.prod_fiberwise_of_maps_to' hm F]
        simp only [Finset.prod_const, Finset.filter_filter, and_comm]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  change (∏ _ : Fin (g-1), ∏ j : Fin h, v j) * (∏ i : I, v i.val) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_coe_sort,
    fibers, fibers, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul, Nat.mul_comm _ (g-1), ← pow_add]




open scoped Classical in
private theorem countWords {M : Type} [Fintype M] [DecidableEq M]
    (w : M → ℕ) (ban : M → Prop) [DecidablePred ban] (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ.filter (fun x : M → Fin (n+1) =>
      (∑ j, w j * (x j).val) = n ∧ (∀ j, Odd (w j) → (x j).val ≤ 1))).filter
      (fun x => ∀ j, ban j → (x j).val = 0)).card =
      (∏ j : M, if ban j then (1 : Polynomial ℕ) else if Odd (w j) then
        1 + Polynomial.X^(w j) else ∑ k ∈ Finset.range (n+1), Polynomial.X^(w j * k)
        : Polynomial ℕ).coeff n := by
  let f (j : M) (k : ℕ) : Polynomial ℕ :=
    if (Odd (w j) → k ≤ 1) ∧ (ban j → k = 0) then Polynomial.X^(w j * k) else 0
  have hf (j : M) :
      (if ban j then (1 : Polynomial ℕ) else if Odd (w j) then 1 + Polynomial.X^(w j)
        else ∑ k ∈ Finset.range (n+1), Polynomial.X^(w j * k)) =
      ∑ k : Fin (n+1), f j k.val := by
    rw [← Finset.sum_range (f j)]
    by_cases hb : ban j
    · rw [ite_eq_left hb, Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [f]
      · intro k _ hk
        simp [f,hb,hk]
    by_cases ho : Odd (w j)
    · have he : (∑ k ∈ Finset.range 2, f j k) = ∑ k ∈ Finset.range (n+1), f j k := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro k _ hk
        have hk' : ¬ k ≤ 1 := by simp only [Finset.mem_range] at hk; omega
        simp [f,hb,ho,hk']
      rw [← he]
      simp [Finset.sum_range_succ,f,hb,ho]
    · simp [f,hb,ho]
  simp_rw [hf]
  rw [Fintype.prod_sum (κ := fun _ : M => Fin (n+1)) (fun j k => f j k.val),
    Polynomial.finsetSum_coeff, Finset.filter_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [f]
  rw [Fintype.prod_ite_zero, Finset.prod_pow_eq_pow_sum]
  simp only [forall_and]
  split_ifs <;> simp_all only [Polynomial.coeff_zero, Polynomial.coeff_X_pow] <;> grind

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.DiagonalCoinvariantsCarryFiniteProduct : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (g n h : ℕ), 1 < g →
      30 * (2*g-2) < n →
      let J := Fin h
      ∀ (deg : J → ℕ) (I D : Finset J)
        (br : ↥I → J → J → E),
        (∀ j, 1 ≤ deg j ∧ deg j ≤ n) →
        (∀ i j l, br i j l ≠ 0 → deg l = deg i.val + deg j) →
        (∀ i j l, j ∈ I → br i j l ≠ 0 → l ∈ I) →
        Submodule.span E (Set.range fun p : ↥I × J => br p.1 p.2) =
          Submodule.span E (Set.range fun i : ↥D =>
            (Pi.single i.val (1 : E) : J → E)) →
        let M := (Fin (g-1) × J) ⊕ ↥I
        let idx : M → J := Sum.elim Prod.snd Subtype.val
        let arm : M → ℕ := Sum.elim (fun p : Fin (g-1) × J => p.1.val) (fun _ => g-1)
        let w := fun j : M => deg (idx j)
        let action := fun (i : ↥I) (j l : M) =>
          if arm j = arm l then br i (idx j) (idx l) else (0 : E)
        let Word := Finset.univ.filter (fun x : M → Fin (n+1) =>
          (∑ j, w j * (x j).val) = n ∧ (∀ j, Odd (w j) → (x j).val ≤ 1))
        let A := ↥Word → E
        ∀ ord : M → ℕ, Function.Injective ord →
          let pre := fun (x : M → ℕ) (j : M) =>
            ∑ l ∈ Finset.univ.filter (fun l => ord l < ord j), w l * x l
          let rel := Submodule.span E {z : A | ∃ (i : ↥I) (x : M → ℕ),
            deg i.val + (∑ j, w j * x j) = n ∧
            (∀ j, Odd (w j) → x j ≤ 1) ∧
            z = fun y : ↥Word => ∑ j : M, ∑ l : M,
              let a := Function.update x j (x j - 1)
              if 0 < x j ∧ (∀ b, (y.val b).val =
                a b + (if b = l then 1 else 0)) then
                (x j : E) * (-1 : E) ^ (w j * pre x j + w l * pre a l) *
                  action i j l else 0}
          let Q := A ⧸ rel
          let keep := Word.filter fun x => ∀ j, idx j ∈ D → (x j).val = 0
          let mult := fun a : ℕ =>
            (g-1) * (Finset.univ.filter fun j => deg j = a ∧ j ∉ D).card +
              (I.filter fun j => deg j = a ∧ j ∉ D).card
          let X : Polynomial ℕ := Polynomial.X
          let P := ∏ a ∈ Finset.Icc 1 n,
            (if Odd a then 1 + X^a else ∑ j ∈ Finset.range (n+1), X^(a*j)) ^ mult a
          let ins := fun f : ↥keep → E => (Submodule.mkQ rel)
            (fun y : ↥Word => if hy : y.val ∈ keep then f ⟨y.val,hy⟩ else 0)
          keep.card = P.coeff n ∧ Function.Injective ins ∧
            P.coeff n ≤ Module.finrank E Q ∧
            ∀ (t : ℕ) (Y Z : Type) [AddCommGroup Y] [Module E Y]
              [AddCommGroup Z] [Module E Z] (a : (Fin t → Q) →ₗ[E] Y) (b : Y →ₗ[E] Z),
              Function.Injective (b.comp a) →
              Function.Injective (fun x : Fin t → ↥keep → E =>
                b (a (fun j => ins (x j))))) := by
  classical
  intro E _ _ g n h hg hn J deg I D br hd _ _ hspan
  intro M idx arm w action Word A ord _ pre rel Q keep mult X P ins
  have hcard : keep.card = P.coeff n := by
    let F : ℕ → Polynomial ℕ := fun a =>
      if Odd a then 1 + X^a else ∑ k ∈ Finset.range (n+1), X^(a*k)
    exact (countWords w (fun j => idx j ∈ D) n (by omega)).trans
      (congrArg (fun p : Polynomial ℕ => p.coeff n) (groupProd g n h deg I D hd F))
  have hs (i : ↥I) (j l : J) (he : br i j l ≠ 0) : l ∈ D := by
    by_contra hl
    have hb : br i j ∈ Submodule.span E (Set.range fun p : ↥I × J => br p.1 p.2) :=
      Submodule.subset_span ⟨(i,j), rfl⟩
    rw [hspan] at hb
    have hk : Submodule.span E (Set.range fun i : ↥D =>
          (Pi.single i.val (1 : E) : J → E)) ≤ LinearMap.ker (LinearMap.proj l : (J → E) →ₗ[E] E) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      exact LinearMap.mem_ker.mpr (show (Pi.single d.val (1 : E) : J → E) l = 0 from
        Pi.single_eq_of_ne (fun e : l = d.val => hl (e.symm ▸ d.property)) _)
    exact he (LinearMap.mem_ker.mp (hk hb))
  have vanish (y : ↥keep) :
      rel ≤ LinearMap.ker (LinearMap.proj (⟨y.val, (Finset.mem_filter.mp y.property).1⟩ : ↥Word) :
        A →ₗ[E] E) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,_,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    dsimp only
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    dsimp only
    split
    · next hy =>
        have hb : br i (idx j) (idx l) = 0 := by
          by_contra he
          have hz := (Finset.mem_filter.mp y.property).2 l (hs i _ _ he)
          have hu := hy.2 l
          simp only [↓reduceIte] at hu
          omega
        simp [action, hb]
    · rfl
  let extn : (↥keep → E) →ₗ[E] A :=
    { toFun := fun f y => if hy : y.val ∈ keep then f ⟨y.val,hy⟩ else 0
      map_add' := by intro f g; funext y; by_cases hy : y.val ∈ keep <;> simp [A, hy]
      map_smul' := by intro c f; funext y; by_cases hy : y.val ∈ keep <;> simp [A, hy] }
  let T := rel.mkQ.comp extn
  have hi : Function.Injective T := by
    intro f g e
    have hz : extn f - extn g ∈ LinearMap.ker rel.mkQ := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr e
    rw [Submodule.ker_mkQ] at hz
    funext y
    have he := LinearMap.mem_ker.mp (vanish y hz)
    let z : ↥Word := ⟨y.val, (Finset.mem_filter.mp y.property).1⟩
    change extn f z - extn g z = 0 at he
    simpa [extn, z, y.property, sub_eq_zero] using he
  have hi' : Function.Injective ins := hi
  refine ⟨hcard, hi', ?_, ?_⟩
  · have H := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_coe, hcard] at H
    exact H
  · intro t Y Z _ _ _ _ a b hab x y he
    have hxy : (fun j => ins (x j)) = (fun j => ins (y j)) := hab he
    exact funext fun j => hi' (congrFun hxy j)
