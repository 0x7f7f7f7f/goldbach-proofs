import Mathlib
import Conjectures.LanglandsBridges.MinusculeConicOrbitSupertrace.Part2

theorem Conjectures.LanglandsBridges.MinusculeConicOrbitSupertrace : (by
  classical
  exact
      ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
        (w : Fin 27 → Fin 6 → ℤ),
        let Ctn := fun i j : Fin 6 =>
          if i = j then (2 : ℤ)
          else if (i,j) ∈ ({(0,1),(0,2),(2,3),(0,4),(4,5)} :
                    Finset (Fin 6 × Fin 6)) ∨
                  (j,i) ∈ ({(0,1),(0,2),(2,3),(0,4),(4,5)} :
                    Finset (Fin 6 × Fin 6)) then -1 else 0
        let op := fun (i : Fin 6) (s : ℤ) (r t : Fin 27) =>
          if ∀ j, w r j = w t j + s * Ctn i j then (1 : E) else 0
        let Word := fun n : ℕ => Fin n → Fin 27
        Function.Injective w →
        (∃ i : Fin 6, (i = 3 ∨ i = 5) ∧
          ∃ r : Fin 27, ∀ j : Fin 6, w r j = if j = i then 1 else 0) →
        (∀ r : Fin 27, ∀ i : Fin 6, ∃ t : Fin 27,
          ∀ j : Fin 6, w t j = w r j - w r i * Ctn i j) →
        let wt := fun {m : ℕ} (x : Word m) (i : Fin 6) => ∑ j, w (x j) i
        let Lie := fun (m : ℕ) (i : Fin 6) (s : ℤ) => Matrix.of fun x y : Word m =>
          ∑ j : Fin m, if Function.update x j (y j) = y
            then op i s (x j) (y j) else 0
        let mult := fun (m : ℕ) (a : Fin 6 → ℤ) =>
          Module.finrank E ↥(Submodule.span E {v : Word m → E |
            (∀ i, (Lie m i 1).mulVec v = 0) ∧ (∀ x, v x ≠ 0 → wt x = a)})
        let localSum := fun (m : ℕ) (split : Bool) =>
          ∑ a ∈ Finset.univ.image (fun x : Word m => wt x),
            (mult m a)^ (if split then 2 else 1 : ℕ)
        ∀ (s q : ℕ) (m r d b : Fin s → ℕ) (split : Fin s → Bool)
          (mark : ∀ i, Fin (d i)) (τ : ∀ i, Equiv.Perm (Fin (d i))),
          0 < s → 1 < q →
          (∀ i, 0 < m i ∧ 0 < r i ∧ ∀ x y, ∃ a : ℕ, (τ i ^ a) x = y) →
          ∀ (enc : ∀ i, (Fin (b i) → E) →ₗ[E] Matrix (Word (m i)) (Word (m i)) E)
            (dec : ∀ i, Matrix (Word (m i)) (Word (m i)) E →ₗ[E] (Fin (b i) → E)),
            (∀ i, Function.LeftInverse (dec i) (enc i)) →
            (∀ i X, (X ∈ LinearMap.range (enc i) ↔
              (∀ (j : Fin 6) (a : ℤ), (a = 1 ∨ a = -1) →
                Lie (m i) j a * X = X * Lie (m i) j a))) →
            let O := ∀ i : Fin s, Fin (d i) → Fin (b i)
            let A := fun (i : Fin s) (x y : Fin (b i)) =>
              let z := enc i (fun j => if j = y then 1 else 0)
              dec i (if split i then z else z.transpose) x
            let R := fun x y : O =>
              ∏ i, ∏ j : Fin (d i),
                if j = mark i then A i (x i j) (y i (τ i j))
                else if x i j = y i (τ i j) then (1 : E) else 0
            let factor := (q : E) ^ (∑ i, d i * r i)
            let count := ∏ i, (localSum (m i) (split i) : E)
            ∀ (t u : Bool → ℕ)
              (F : ∀ a, Matrix (Fin (t a)) (Fin (t a)) E)
              (G : ∀ a, Matrix (Fin (u a)) (Fin (u a)) E)
              (J : ∀ a, Matrix (Fin (u a)) (Fin (t a) × O) E)
              (P : ∀ a, Matrix (Fin (t a) × O) (Fin (u a)) E),
              let T := fun a => Matrix.of fun x y : Fin (t a) × O =>
                factor * F a x.1 y.1 * R x.2 y.2
              (∀ a, P a * J a = 1 ∧ G a * J a = J a * T a) →
              let g := fun a => (G a * J a * P a).trace
              let base := (F false).trace - (F true).trace
              (∀ a v, ∃ z, (G a).mulVec ((J a).mulVec v) = (J a).mulVec z) ∧
              (∀ i, 0 < localSum (m i) (split i)) ∧
              g false - g true = factor * base * count ∧
              (base ≠ 0 → g false - g true ≠ 0)) := by
  classical
  intro E _ _ _ w Ctn op Word hinj homega hrefl wt Lie mult localSum
    s q m r d b split mark τ hs hq hmrd enc dec hleft hrange O A R factor count
    t u F G J P T hPG g base
  open MinusculeConicHelpers in
  have hCtn_eq : Ctn = Ctn0 := rfl
  let ι : ℚ →+* E := Rat.castHom E
  have hLie_map : ∀ (mi : ℕ) (j : Fin 6) (c : ℤ),
      Lie mi j c = (lieQ w mi j c).map ι := by
    intro mi j c; ext x y
    simp only [Lie, lieQ, Matrix.of_apply, Matrix.map_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hu : Function.update x p (y p) = y
    · rw [if_pos hu, if_pos hu]; dsimp only [op, opQ]
      have hc_eq : (∀ k, w (x p) k = w (y p) k + c * Ctn j k) ↔
          (∀ k, w (x p) k = w (y p) k + c * Ctn0 j k) := Iff.rfl
      by_cases hw : ∀ k, w (x p) k = w (y p) k + c * Ctn0 j k
      · rw [if_pos (hc_eq.mpr hw), if_pos hw, map_one]
      · rw [if_neg (mt hc_eq.mp hw), if_neg hw, map_zero]
    · rw [if_neg hu, if_neg hu, map_zero]
  -- Helper: mult mi a = finrank ℚ (hwSub w mi a)
  have hmult_eq : ∀ (mi : ℕ) (a : Fin 6 → ℤ),
      mult mi a = Module.finrank ℚ (hwSub w mi a) := fun mi a => by
    dsimp only [mult]
    have hset : {v : Word mi → E |
          (∀ j : Fin 6, (Lie mi j 1).mulVec v = 0) ∧ (∀ x : Word mi, v x ≠ 0 → wt x = a)} =
        {v : (Fin mi → Fin 27) → E |
          (∀ j : Fin 6, ((lieQ w mi j 1).map ι).mulVec v = 0) ∧
          (∀ x : Fin mi → Fin 27, v x ≠ 0 → wtW w mi x = a)} := by
      ext v; simp only [Set.mem_setOf_eq, hLie_map]; rfl
    rw [hset]
    exact finrank_hwSub_eq_E w mi a
  -- Helper: compute trace (Matrix.of (A i)) = (localSum (m i) (split i) : E)
  have htrace_A : ∀ i : Fin s,
      (Matrix.of (A i)).trace = (localSum (m i) (split i) : E) := fun i => by
    have htr := trace_commutant_op w hinj homega hrefl (m i) (b i) (split i)
      (enc i) (dec i) (hleft i) (fun X => by
        rw [hrange i X]
        constructor
        · intro h j c hc; rw [← hLie_map (m i) j c]; exact h j c hc
        · intro h j c hc; rw [hLie_map (m i) j c]; exact h j c hc)
    rw [htr]
    dsimp only [localSum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmult_eq (m i) a]
  -- Part 1
  have hpart1 : ∀ a v, ∃ z, (G a).mulVec ((J a).mulVec v) = (J a).mulVec z := fun a v =>
    ⟨(T a).mulVec v, by rw [Matrix.mulVec_mulVec, (hPG a).2, ← Matrix.mulVec_mulVec]⟩
  -- Part 2
  have hpart2 : ∀ i : Fin s, 0 < localSum (m i) (split i) := by
    intro i
    have hne : (Finset.univ : Finset (Word (m i))).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    obtain ⟨x0, _, hx0_max⟩ := Finset.exists_max_image Finset.univ (fun x : Word (m i) => ht (wt x)) hne
    let a0 := wt x0
    let e0 : Word (m i) → E := Pi.single x0 1
    have he0_ne : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h x0
    have he0_hw : ∀ j : Fin 6, (Lie (m i) j 1).mulVec e0 = 0 := fun j => funext fun y => by
      simp only [Matrix.mulVec, dotProduct, e0, Pi.single_apply, Pi.zero_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_contra hne0
      rw [hLie_map (m i) j 1, Matrix.map_apply] at hne0
      have hqne : lieQ w (m i) j 1 y x0 ≠ 0 := fun h0 => hne0 (by rw [h0, map_zero])
      have hsh := lieQ_wt_shift w (m i) j 1 y x0 hqne
      have hht : ht (wt y) = ht (wt x0) + 1 := by
        have hwt_eq : wt y = fun k => wt x0 k + Ctn0 j k := funext fun k => by
          have hk : wt y k = wt x0 k + 1 * Ctn0 j k := hsh k
          linarith
        rw [hwt_eq, ht_add, ht_Ctn0]
      have hle := hx0_max y (Finset.mem_univ y)
      omega
    have hmult_pos : 0 < mult (m i) a0 := by
      have hmem : e0 ∈ Submodule.span E {v : Word (m i) → E |
          (∀ j, (Lie (m i) j 1).mulVec v = 0) ∧ (∀ x, v x ≠ 0 → wt x = a0)} :=
        Submodule.subset_span ⟨he0_hw, fun x hx => by
          simp only [e0, Pi.single_apply] at hx; split_ifs at hx with h; subst h; rfl; exact absurd rfl hx⟩
      have hne_bot : Submodule.span E {v : Word (m i) → E |
          (∀ j, (Lie (m i) j 1).mulVec v = 0) ∧ (∀ x, v x ≠ 0 → wt x = a0)} ≠ ⊥ := fun hb =>
        he0_ne (by rwa [hb] at hmem)
      exact Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)
    have hterm_pos : 0 < mult (m i) a0 ^ (if split i then 2 else 1 : ℕ) :=
      pow_pos hmult_pos _
    dsimp only [localSum]
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun a => mult (m i) a ^ (if split i then 2 else 1 : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem (fun x => wt x) (Finset.mem_univ x0)))
  -- Part 3
  have htrace_R : (Matrix.of R).trace = count := by
    dsimp only [Matrix.trace, Matrix.diag, Matrix.of_apply, R, count]
    rw [show (∑ f : O, ∏ i : Fin s, ∏ j : Fin (d i),
          if j = mark i then A i (f i j) (f i (τ i j))
          else if f i j = f i (τ i j) then (1 : E) else 0) =
        ∏ i : Fin s, ∑ fi : Fin (d i) → Fin (b i), ∏ j : Fin (d i),
          if j = mark i then A i (fi j) (fi (τ i j))
          else if fi j = fi (τ i j) then (1 : E) else 0 from
      (Fintype.prod_sum (fun i (fi : Fin (d i) → Fin (b i)) => ∏ j : Fin (d i),
          if j = mark i then A i (fi j) (fi (τ i j))
          else if fi j = fi (τ i j) then (1 : E) else 0)).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    have htr := trace_cycle_contraction (mark i) (τ i) (hmrd i).2.2 (Matrix.of (A i))
    simp only [Matrix.of_apply] at htr
    exact htr.trans (htrace_A i)
  have hga : ∀ a : Bool, g a = factor * (F a).trace * count := fun a => by
    calc g a = (G a * J a * P a).trace := rfl
      _ = (P a * (G a * J a)).trace := by rw [Matrix.trace_mul_comm]
      _ = (P a * (J a * T a)).trace := by rw [(hPG a).2]
      _ = ((P a * J a) * T a).trace := by rw [Matrix.mul_assoc]
      _ = (T a).trace := by rw [(hPG a).1, Matrix.one_mul]
      _ = factor * (F a).trace * (Matrix.of R).trace := by
          simp only [Matrix.trace, Matrix.diag, T, Matrix.of_apply, Fintype.sum_prod_type,
            Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = factor * (F a).trace * count := by rw [htrace_R]
  have hpart3 : g false - g true = factor * base * count := by
    rw [hga false, hga true]; dsimp only [base]; ring
  -- Part 4
  have hpart4 : base ≠ 0 → g false - g true ≠ 0 := by
    intro hbase
    rw [hpart3]
    have hfac_ne : factor ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have hcnt_ne : count ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpart2 i))
    exact mul_ne_zero (mul_ne_zero hfac_ne hbase) hcnt_ne
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩
