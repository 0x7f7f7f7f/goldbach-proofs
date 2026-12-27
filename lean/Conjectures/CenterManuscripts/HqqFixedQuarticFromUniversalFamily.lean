import Mathlib

open Encodable

theorem m3u_encode_toSum (z : ℤ) : encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

theorem m3u_prim_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (m3u_encode_toSum z).symm)

theorem m3u_prim_ofSum : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← m3u_encode_toSum, Equiv.apply_symm_apply])

theorem m3u_prim_pos : Primrec (fun z : ℤ => z.toNat) :=
  (Primrec.sumCasesOn m3u_prim_toSum (Primrec₂.right : Primrec₂ fun (_ : ℤ) (m : ℕ) => m)
    (Primrec₂.const 0 : Primrec₂ fun (_ : ℤ) (_ : ℕ) => (0 : ℕ))).of_eq fun z => by
    cases z <;> rfl

theorem m3u_prim_neg : Primrec (fun z : ℤ => (-z).toNat) :=
  (Primrec.sumCasesOn m3u_prim_toSum (Primrec₂.const 0 : Primrec₂ fun (_ : ℤ) (_ : ℕ) => (0 : ℕ))
    (Primrec.succ.comp₂ Primrec₂.right : Primrec₂ fun (_ : ℤ) (m : ℕ) => m.succ)).of_eq fun z => by
    rcases z with m | m
    · show (0 : ℕ) = (-(Int.ofNat m)).toNat
      simp
    · rfl

theorem m3u_prim_subNat : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) :=
  (m3u_prim_ofSum.comp (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.sumInr.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
      (Primrec.const 1))))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs with h
    · simp [Equiv.intEquivNatSumNat]
      omega
    · simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]
      omega

theorem m3u_prim_mul : Primrec₂ (fun a b : ℤ => a * b) :=
  (m3u_prim_subNat.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (m3u_prim_pos.comp Primrec.fst)
      (m3u_prim_pos.comp Primrec.snd)) (Primrec.nat_mul.comp (m3u_prim_neg.comp Primrec.fst)
      (m3u_prim_neg.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (m3u_prim_pos.comp Primrec.fst)
      (m3u_prim_neg.comp Primrec.snd)) (Primrec.nat_mul.comp (m3u_prim_neg.comp Primrec.fst)
      (m3u_prim_pos.comp Primrec.snd)))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    have ha := Int.toNat_sub_toNat_neg a
    have hb := Int.toNat_sub_toNat_neg b
    dsimp only
    push_cast
    linear_combination ((b.toNat : ℤ) - ((-b).toNat : ℤ)) * ha + a * hb

theorem m3u_prim_add : Primrec₂ (fun a b : ℤ => a + b) :=
  (m3u_prim_subNat.comp
    (Primrec.nat_add.comp (m3u_prim_pos.comp Primrec.fst) (m3u_prim_pos.comp Primrec.snd))
    (Primrec.nat_add.comp (m3u_prim_neg.comp Primrec.fst)
      (m3u_prim_neg.comp Primrec.snd))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    have ha := Int.toNat_sub_toNat_neg a
    have hb := Int.toNat_sub_toNat_neg b
    dsimp only
    push_cast
    linear_combination ha + hb

theorem m3u_prim_cast : Primrec (fun n : ℕ => (n : ℤ)) :=
  (m3u_prim_ofSum.comp Primrec.sumInl).of_eq fun _ => rfl


theorem Conjectures.CenterManuscripts.HqqFixedQuarticFromUniversalFamily : (∃ m : ℕ, ∃ P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ, P.totalDegree ≤ 4 ∧ ∀ W : ℕ → Prop, REPred W → ∃ i : ℕ, ∀ e : ℕ, (W e ↔ ∃ x : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim (![(i:ℚ), (e:ℚ)] : Fin 2 → ℚ) x) P = 0)) → (∃ n : ℕ, ∀ V : ℕ → Prop, REPred V → ∃ f : ℕ → List (ℤ × List ℕ), Computable f ∧ ∀ e : ℕ, (∀ t ∈ f e, t.2.length ≤ 4 ∧ ∀ j ∈ t.2, j < n) ∧ (V e ↔ ∃ x : Fin n → ℚ, MvPolynomial.aeval x (((f e).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum) = 0)) := by
  intro h
  obtain ⟨m, P, hdeg, hP⟩ := h
  refine ⟨m, fun V hV => ?_⟩
  obtain ⟨i, hi⟩ := hP V hV
  classical
  set word : (Fin 2 ⊕ Fin m →₀ ℕ) → List ℕ :=
    fun d => Finset.univ.toList.flatMap fun j => List.replicate (d (Sum.inr j)) j.val with hword
  have hpow : ∀ k : ℕ, Computable (fun e : ℕ => (e : ℤ) ^ k) := by
    intro k
    induction k with
    | zero => simpa using Computable.const (1 : ℤ)
    | succ k ih =>
      have : (fun e : ℕ => (e : ℤ) ^ (k + 1)) = fun e : ℕ => (e : ℤ) * (e : ℤ) ^ k := by
        funext e
        rw [pow_succ']
      rw [this]
      exact Computable₂.comp m3u_prim_mul.to_comp m3u_prim_cast.to_comp ih
  have hcomp : ∀ L : List (Fin 2 ⊕ Fin m →₀ ℕ),
      Computable (fun e : ℕ => L.map fun d =>
        (P.coeff d * (i : ℤ) ^ (d (Sum.inl 0)) * (e : ℤ) ^ (d (Sum.inl 1)), word d)) := by
    intro L
    induction L with
    | nil => simpa using Computable.const ([] : List (ℤ × List ℕ))
    | cons d L ih =>
      have hhead : Computable (fun e : ℕ =>
          (P.coeff d * (i : ℤ) ^ (d (Sum.inl 0)) * (e : ℤ) ^ (d (Sum.inl 1)), word d)) :=
        Computable.pair
          (Computable₂.comp m3u_prim_mul.to_comp (Computable.const _) (hpow _))
          (Computable.const _)
      simpa [List.map_cons] using Computable₂.comp Computable.list_cons hhead ih
  refine ⟨fun e => P.support.toList.map fun d =>
    (P.coeff d * (i : ℤ) ^ (d (Sum.inl 0)) * (e : ℤ) ^ (d (Sum.inl 1)), word d),
    hcomp _, fun e => ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    have hd' : d ∈ P.support := by
      have := Finset.mem_toList.mp hd
      exact this
    constructor
    · have hlen : (word d).length = ∑ j : Fin m, d (Sum.inr j) := by
        rw [hword]
        simp only [List.length_flatMap, List.length_replicate]
        have h1 : ((Finset.univ.toList.map (fun j => d (Sum.inr j)) : List ℕ) :
            Multiset ℕ) = Finset.univ.val.map (fun j => d (Sum.inr j)) := by
          simp only [Finset.toList]
          rw [← Multiset.map_coe, Multiset.coe_toList]
        calc (Finset.univ.toList.map (fun j => d (Sum.inr j))).sum
            = ((Finset.univ.toList.map (fun j => d (Sum.inr j)) : List ℕ) :
                Multiset ℕ).sum := by simp
          _ = (Finset.univ.val.map (fun j => d (Sum.inr j))).sum := by rw [h1]
          _ = ∑ j : Fin m, d (Sum.inr j) := rfl
      rw [hlen]
      have htot : (∑ j : Fin m, d (Sum.inr j)) ≤ d.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        have hsub : (Finset.univ.image Sum.inr) ⊆ d.support ∪ Finset.univ.image Sum.inr :=
          Finset.subset_union_right
        calc (∑ j : Fin m, d (Sum.inr j))
            = ∑ s ∈ Finset.univ.image Sum.inr, d s := by
              rw [Finset.sum_image]
              intro a _ b _ hab
              exact Sum.inr.inj hab
          _ ≤ ∑ s ∈ d.support ∪ Finset.univ.image Sum.inr, d s :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => Nat.zero_le _)
          _ = ∑ s ∈ d.support, d s := by
              apply Eq.symm
              apply Finset.sum_subset Finset.subset_union_left
              intro s _ hs
              by_contra hne
              exact hs (Finsupp.mem_support_iff.mpr hne)
      exact le_trans htot (le_trans (MvPolynomial.le_totalDegree hd') hdeg)
    · intro j hj
      rw [hword] at hj
      obtain ⟨j', _, hj'⟩ := List.mem_flatMap.mp hj
      have : j = j'.val := by
        have := List.mem_replicate.mp hj'
        exact this.2
      rw [this]
      exact j'.isLt
  · have hsumlist : ∀ (s : Finset (Fin 2 ⊕ Fin m →₀ ℕ))
        (g : (Fin 2 ⊕ Fin m →₀ ℕ) → ℚ), (s.toList.map g).sum = ∑ d ∈ s, g d := by
      intro s g
      have h1 : ((s.toList.map g : List ℚ) : Multiset ℚ) = s.val.map g := by
        simp only [Finset.toList]
        rw [← Multiset.map_coe, Multiset.coe_toList]
      calc (s.toList.map g).sum
          = ((s.toList.map g : List ℚ) : Multiset ℚ).sum := by simp
        _ = (s.val.map g).sum := by rw [h1]
        _ = ∑ d ∈ s, g d := rfl
    have hprodlist : ∀ (s : Finset (Fin m)) (g : Fin m → ℚ),
        (s.toList.map g).prod = ∏ j ∈ s, g j := by
      intro s g
      have h1 : ((s.toList.map g : List ℚ) : Multiset ℚ) = s.val.map g := by
        simp only [Finset.toList]
        rw [← Multiset.map_coe, Multiset.coe_toList]
      calc (s.toList.map g).prod
          = ((s.toList.map g : List ℚ) : Multiset ℚ).prod := by simp
        _ = (s.val.map g).prod := by rw [h1]
        _ = ∏ j ∈ s, g j := rfl
    have key : ∀ x : Fin m → ℚ,
        MvPolynomial.aeval x (((P.support.toList.map fun d =>
          (P.coeff d * (i : ℤ) ^ (d (Sum.inl 0)) * (e : ℤ) ^ (d (Sum.inl 1)), word d)).map
          fun t => MvPolynomial.C t.1 * (t.2.map fun j =>
            if h : j < m then (MvPolynomial.X (⟨j, h⟩ : Fin m) :
              MvPolynomial (Fin m) ℤ) else 0).prod).sum)
        = MvPolynomial.aeval (Sum.elim (![(i:ℚ), (e:ℚ)] : Fin 2 → ℚ) x) P := by
      intro x
      have hmono : ∀ d : Fin 2 ⊕ Fin m →₀ ℕ,
          MvPolynomial.aeval x (MvPolynomial.C
              (P.coeff d * (i : ℤ) ^ (d (Sum.inl 0)) * (e : ℤ) ^ (d (Sum.inl 1))) *
            ((word d).map fun j => if h : j < m then
              (MvPolynomial.X (⟨j, h⟩ : Fin m) : MvPolynomial (Fin m) ℤ) else 0).prod)
          = MvPolynomial.aeval (Sum.elim (![(i:ℚ), (e:ℚ)] : Fin 2 → ℚ) x)
              (MvPolynomial.monomial d (P.coeff d)) := by
        intro d
        have hwordprod : ((word d).map fun j =>
            if h : j < m then x ⟨j, h⟩ else 0).prod
            = ∏ j : Fin m, (x j) ^ (d (Sum.inr j)) := by
          have hgen : ∀ L : List (Fin m),
              ((L.flatMap fun j => List.replicate (d (Sum.inr j)) j.val).map
                fun k => if h : k < m then x ⟨k, h⟩ else 0).prod
              = (L.map fun j => (x j) ^ (d (Sum.inr j))).prod := by
            intro L
            induction L with
            | nil => simp
            | cons j L ih =>
              simp only [List.flatMap_cons, List.map_append, List.prod_append,
                List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
              congr 1
              rw [dif_pos j.isLt]
          rw [hword, hgen, hprodlist]
        have hprod : d.prod (fun s k =>
              (Sum.elim (![(i:ℚ), (e:ℚ)] : Fin 2 → ℚ) x s) ^ k)
            = (i : ℚ) ^ (d (Sum.inl 0)) * (e : ℚ) ^ (d (Sum.inl 1)) *
              ∏ j : Fin m, (x j) ^ (d (Sum.inr j)) := by
          rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _)
            (fun s k => (Sum.elim (![(i:ℚ), (e:ℚ)] : Fin 2 → ℚ) x s) ^ k)
            (fun s _ => by simp)]
          rw [Fintype.prod_sum_type, Fin.prod_univ_two]
          simp [mul_assoc]
        rw [map_mul, MvPolynomial.aeval_C, map_list_prod, List.map_map]
        have hmap : ((word d).map ((MvPolynomial.aeval x) ∘ fun j =>
            if h : j < m then (MvPolynomial.X (⟨j, h⟩ : Fin m) :
              MvPolynomial (Fin m) ℤ) else 0))
            = (word d).map (fun j => if h : j < m then x ⟨j, h⟩ else 0) := by
          apply List.map_congr_left
          intro j _
          by_cases hj : j < m <;> simp [hj]
        rw [hmap, hwordprod, MvPolynomial.aeval_monomial, hprod]
        push_cast
        ring
      rw [List.map_map, map_list_sum, List.map_map, hsumlist]
      have hPexp : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) :=
        MvPolynomial.as_sum P
      conv_rhs => rw [hPexp, map_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact hmono d
    rw [hi e]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [key x]; exact hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [← key x]; exact hx⟩
