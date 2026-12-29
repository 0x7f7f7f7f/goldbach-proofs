import Mathlib

private theorem woDrop {k : Type} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (r b : ℕ) (hb : 0 < b) (hbr : b ≤ r)
    (P : MvPolynomial (Fin n) k) (hp : MvPolynomial.IsWeightedHomogeneous a P b)
    (x : Fin n → k) (hx : ∀ j, a j < r → x j = 0) :
    MvPolynomial.eval x P = ∑ j, MvPolynomial.lcoeff k (Finsupp.single j 1) P * x j := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | monomial s c hs =>
    by_cases h : ∃ j, s = Finsupp.single j 1
    · obtain ⟨j,rfl⟩ := h
      simp [MvPolynomial.eval_monomial,Finsupp.single_eq_single_iff,ite_mul]
    have hlin : (∑ j, MvPolynomial.lcoeff k (Finsupp.single j 1)
        (MvPolynomial.monomial s c) * x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : s ≠ Finsupp.single j 1 := fun hj => h ⟨j,hj⟩
      simp [hne]
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0,map_zero] at hs
      exact hb.ne hs
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
    have hne := Finsupp.mem_support_iff.mp hi
    let t := s - Finsupp.single i 1
    have he : t + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel hne
    have ht : t ≠ 0 := by
      intro ht0
      rw [ht0,zero_add] at he
      exact h ⟨i,he.symm⟩
    have hw : Finsupp.weight a t + a i = b := (Finsupp.weight_sub_single_add hne).trans hs
    have htpos : 0 < Finsupp.weight a t := by
      obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr ht
      exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)).trans_le
        (Finsupp.le_weight a (ha j).ne' t)
    have hxi := hx i (by omega)
    rw [hlin,← he,MvPolynomial.monomial_add_single,map_mul,pow_one,
      MvPolynomial.eval_X,hxi,mul_zero]

private theorem woZero {k : Type} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (b : ℕ) (P : MvPolynomial (Fin n) k) (hp : MvPolynomial.IsWeightedHomogeneous a P b)
    (j : Fin n) (hj : a j ≠ b) :
    MvPolynomial.lcoeff k (Finsupp.single j 1) P = 0 := by
  exact hp.coeff_eq_zero _ (by simpa only [Finsupp.weight_single,one_smul] using hj)


private theorem woCard {k D J : Type} [Field k] [IsAlgClosed k] [Fintype D] [Fintype J]
    (P : J → MvPolynomial D k) (hp : ∀ j, MvPolynomial.eval 0 (P j) = 0)
    (hz : ∀ x : D → k, (∀ j, MvPolynomial.eval x (P j) = 0) → x = 0) :
    Fintype.card D ≤ Fintype.card J := by
  classical
  let I (s : Finset D) := Ideal.span (MvPolynomial.X '' (s : Set D) : Set (MvPolynomial D k))
  have hprime (s : Finset D) : (I s).IsPrime := MvPolynomial.span_X_image_isPrime _
  -- Adding each coordinate gives a strict inclusion of prime ideals.
  have lower (s : Finset D) : (s.card : ENat) ≤ (I s).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hlt : I s < I (insert i s) := by
        refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono ?_)) ?_
        · intro x hx
          exact Finset.mem_insert_of_mem hx
        · intro h
          have hx : MvPolynomial.X i ∈ I s :=
            h (Ideal.subset_span ⟨i, Finset.mem_insert_self i s, rfl⟩)
          unfold I at hx
          rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker,
            MvPolynomial.aeval_X] at hx
          simp [hi] at hx
      have := hprime s
      have := hprime (insert i s)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  -- Nullstellensatz identifies the radical with the ideal of the origin.
  have hzP : MvPolynomial.zeroLocus k (Ideal.span (Set.range P)) = {0} := by
    rw [MvPolynomial.zeroLocus_span]
    ext x
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, MvPolynomial.aeval_eq_eval,
      Set.mem_singleton_iff]
    exact ⟨hz x, fun h => h.symm ▸ hp⟩
  have hzI : MvPolynomial.zeroLocus k (I Finset.univ) = {0} := by
    unfold I
    rw [MvPolynomial.zeroLocus_span]
    ext x
    simp [funext_iff]
  have hr : (Ideal.span (Set.range P)).radical = I Finset.univ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), hzP, ← hzI,
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, (hprime _).radical]
  have hmin : I Finset.univ ∈ (Ideal.span (Set.range P)).minimalPrimes := by
    have := hprime Finset.univ
    rw [← Ideal.radical_minimalPrimes, hr, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  -- Krull's height theorem counts the equations, allowing repeats.
  apply ENat.natCast_le_natCast.mp
  calc
    (Fintype.card D : ENat) ≤ (I Finset.univ).height := lower Finset.univ
    _ ≤ (Set.range P).encard := Ideal.height_le_encard_of_mem_minimalPrimes_span hmin
    _ ≤ (Fintype.card J : ENat) := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans_eq (by simp [ENat.card_eq_coe_fintype_card])

open MvPolynomial in
private theorem woCut {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (a b : Fin n → ℕ) (F : Fin n → MvPolynomial (Fin n) k)
    (hab : ∀ i, 0 < a i ∧ 0 < b i)
    (hF : ∀ i, IsWeightedHomogeneous a (F i) (b i))
    (hzero : ∀ x : Fin n → k, (∀ i, eval x (F i) = 0) → x = 0)
    (v : Fin n → k) (hv : ∀ i, (∑ j, lcoeff k (Finsupp.single j 1) (F i) * v j) = 0)
    (s : Fin n) (hs : v s ≠ 0) (t : ℕ) (D : Finset (Fin n))
    (hd : ∀ j, t < a j → j ∈ D) (he : ∀ j ∈ D, t < a j ∨ (a j = t ∧ j = s)) :
    D.card ≤ (Finset.univ.filter fun i => t < b i).card := by
  classical
  let E := Finset.univ.filter fun i => t < b i
  let L : MvPolynomial (↥D) k := if h : s ∈ D then X ⟨s,h⟩ else 0
  let Y : Fin n → MvPolynomial (↥D) k := fun j =>
    if h : t < a j then X ⟨j, hd j h⟩
    else if a j = t then C (v j) * L else 0
  let G : ↥E → MvPolynomial (↥D) k := fun i => bind₁ Y (F i.val)
  have hg (x : ↥D → k) (i : ↥E) : eval x (G i) = eval (fun j => eval x (Y j)) (F i) :=
    eval₂Hom_bind₁ (RingHom.id k) x Y (F i)
  have hn (i : Fin n) : eval 0 (F i) = 0 := by
    rw [woDrop a (fun j => (hab j).1) (b i) (b i) (hab i).2 le_rfl (F i) (hF i)
      0 (fun _ _ => rfl)]
    simp
  have hG0 (i : ↥E) : eval 0 (G i) = 0 := by
    have hL : constantCoeff L = 0 := by
      unfold L
      split <;> simp
    have ey : (fun j => eval 0 (Y j)) = 0 := by
      funext j
      unfold Y
      split_ifs <;> simp [hL]
    rw [hg, ey]
    exact hn i
  have hGez (x : ↥D → k) (hx : ∀ i, eval x (G i) = 0) : x = 0 := by
    let y : Fin n → k := fun j => eval x (Y j)
    have hy (j : Fin n) (hj : a j < t) : y j = 0 := by
      simp [y, Y, hj.not_gt, hj.ne]
    have hye (j : Fin n) (hj : a j = t) : y j = v j * eval x L := by
      simp [y, Y, hj]
    have hys : y = 0 := by
      apply hzero
      intro i
      by_cases hi : t < b i
      · let e : ↥E := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        exact (hg x e).symm.trans (hx e)
      rw [woDrop a (fun j => (hab j).1) t (b i) (hab i).2 (le_of_not_gt hi)
        (F i) (hF i) y hy]
      by_cases heq : b i = t
      · rw [← zero_mul (eval x L), ← hv i, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hj : a j = t
        · rw [hye j hj, mul_assoc]
        · rw [woZero a _ _ (hF i) j (heq ▸ hj), zero_mul, zero_mul, zero_mul]
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : a j = b i
        · rw [hy j (by omega), mul_zero]
        · rw [woZero a _ _ (hF i) j hj, zero_mul]
    funext i
    obtain ⟨j,hj⟩ := i
    have z : y j = 0 := congrFun hys j
    rcases he j hj with ha | ⟨ha,rfl⟩
    · simpa [y, Y, ha] using z
    · rw [hye _ ha] at z
      simpa [L, hj, hs] using z
  simpa only [Fintype.card_coe] using woCard G hG0 hGez

private theorem woWeight : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p], 0 < p →
      ∀ (n g : ℕ) (a b : Fin n → ℕ) (F : Fin n → MvPolynomial (Fin n) k),
        1 < g → (∀ i, 0 < a i ∧ 0 < b i) →
        (∀ i, MvPolynomial.IsWeightedHomogeneous a (F i) (b i)) →
        (∀ x : Fin n → k, ((∀ i, MvPolynomial.eval x (F i) = 0) → x = 0)) →
        (∃ v : Fin n → k, v ≠ 0 ∧ ∀ i,
          (∑ j, MvPolynomial.lcoeff k (Finsupp.single j 1) (F i) * v j) = 0) →
        (∑ i, a i) < (∑ i, b i)) := by
  classical
  intro k _ _ p _ _ n g a b F _ hab hF hzero hv
  obtain ⟨v,hv,hlin⟩ := hv
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hv
  change v s ≠ 0 at hs
  let M := (∑ i, a i) + ∑ i, b i
  have ha (j : Fin n) : a j ≤ M :=
    le_trans (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (Nat.le_add_right _ _)
  have hb (j : Fin n) : b j ≤ M :=
    le_trans (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (Nat.le_add_left _ _)
  have sum_layers (c : Fin n → ℕ) (hc : ∀ i, c i ≤ M) :
      (∑ i, c i) = ∑ t ∈ Finset.range (M+1), (Finset.univ.filter fun i => t < c i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    have h : (Finset.range (M+1)).filter (fun t => t < c i) = Finset.range (c i) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hc i
      omega
    rw [← Finset.card_filter, h, Finset.card_range]
  rw [sum_layers a ha, sum_layers b hb]
  have cut := woCut a b F hab hF hzero v hlin s hs
  apply Finset.sum_lt_sum
  · intro t _
    apply cut
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · intro j hj
      exact Or.inl (Finset.mem_filter.mp hj).2
  · refine ⟨a s, Finset.mem_range.mpr (Nat.lt_succ_of_le (ha s)), ?_⟩
    let D := Finset.univ.filter fun i => a s < a i
    have hsd : s ∉ D := by simp [D]
    have hi := cut (a s) (insert s D)
      (fun j hj => Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl (Finset.mem_filter.mp h).2)
    rw [Finset.card_insert_of_notMem hsd] at hi
    exact hi

private theorem woSections (n g : ℕ) (a b : Fin n → ℕ)
    (hg : 1 < g) (sum : (∑ i, a i) < (∑ i, b i))
    (h₀ h₁ : ℤ → ℕ) (hh : ∀ i, (h₀ i : ℤ) - h₁ i = (2*i-1)*((g : ℤ)-1)) :
    (∑ i, (h₁ (1-(a i : ℤ)) + h₁ (b i))) + 2*(g-1) ≤
      ∑ i, (h₀ (1-(a i : ℤ)) + h₀ (b i)) := by
  have hsum :
      (∑ i, ((h₀ (1-(a i : ℤ)) + h₀ (b i) : ℕ) : ℤ)) -
        (∑ i, ((h₁ (1-(a i : ℤ)) + h₁ (b i) : ℕ) : ℤ)) =
      (∑ i, ((b i : ℤ) - a i)) * (2 * ((g : ℤ) - 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    linear_combination (hh (1-(a i : ℤ))) + (hh (b i))
  have hs : (1 : ℤ) ≤ ∑ i, ((b i : ℤ) - a i) := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
    omega
  have hpos := mul_le_mul_of_nonneg_right hs (show (0 : ℤ) ≤ 2 * ((g : ℤ)-1) by omega)
  rw [← Nat.cast_sum, ← Nat.cast_sum] at hsum
  omega



namespace WOLocal
variable {R : Type} [CommRing R] {m I J : Ideal R} {d : ℕ}

private lemma agree (base : Fin d → R) (hb : ∀ i, base i ∈ m)
    (hI : I ≤ m^2 ⊔ Ideal.span (Set.range base)) (hm : I ≤ m) (hmI : m * I ≤ J)
    (f : R →+* (R ⧸ J)) (hker : I ≤ RingHom.ker f)
    (hbase : ∀ i, f (base i) = Ideal.Quotient.mk J (base i))
    (hdiff : ∀ x, f x - Ideal.Quotient.mk J x ∈ Ideal.map (Ideal.Quotient.mk J) I) :
    I ≤ J := by
  let q := Ideal.Quotient.mk J
  have lift (x : R) : ∃ a ∈ I, q a = f x - q x :=
    (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp (hdiff x)
  have ann (x y : R) (hx : x ∈ m) (hy : y ∈ I) : q x * q y = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmI (Ideal.mul_mem_mul hx hy))
  have prod (x y : R) (hy : y ∈ m) : f x * q y = q x * q y := by
    obtain ⟨a, ha, he⟩ := lift x
    apply sub_eq_zero.mp
    rw [← sub_mul, ← he, mul_comm, ann y a hy ha]
  let E : Ideal R := {
    carrier := {x | x ∈ m ∧ f x = q x}, add_mem' := by
      rintro x y ⟨hx, hex⟩ ⟨hy, hey⟩
      exact ⟨m.add_mem hx hy, by rw [map_add, map_add, hex, hey]⟩
    zero_mem' := ⟨m.zero_mem, by rw [map_zero, map_zero]⟩
    smul_mem' := by
      rintro x y ⟨hy, hey⟩
      exact ⟨m.mul_mem_left x hy, by rw [smul_eq_mul, map_mul, map_mul, hey, prod _ _ hy]⟩ }
  have hE : I ≤ E := by
    apply hI.trans
    apply sup_le
    · rw [pow_two]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      obtain ⟨a, ha, he⟩ := lift y
      have hf : f y = q a + q y := (eq_sub_iff_add_eq.mp he).symm
      exact ⟨m.mul_mem_left x hy, by
        rw [map_mul, map_mul, hf, mul_add, prod _ _ (hm ha), prod _ _ hy, ann x a hx ha,
          zero_add]⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨hb i, hbase i⟩
  intro x hx
  have hxE : x ∈ m ∧ f x = q x := hE hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hxE.2.symm.trans (show f x = 0 from hker hx))

end WOLocal

namespace WOLocal
variable {R : Type}

private lemma ncard {o : ℕ} (z : Fin o → R) : (Set.range z).ncard ≤ o := by
  simpa using (Set.ncard_image_le (f := z) (Set.finite_univ : (Set.univ : Set (Fin o)).Finite))

private lemma lower [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (Q : Ideal R) (hQ : Q ≤ IsLocalRing.maximalIdeal R) {b n m : ℕ}
    (hB : Q.spanFinrank ≤ b) (hr : ringKrullDim R = ((n : ENat) : WithBot ENat))
    (hm : m + b ≤ n) : ((m : ENat) : WithBot ENat) ≤ ringKrullDim (R ⧸ Q) := by
  have hle := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank Q
    (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
  rw [hr] at hle
  have ht : ((m : ENat) : WithBot ENat) + ((b : ENat) : WithBot ENat) ≤
      ringKrullDim (R ⧸ Q) + ((b : ENat) : WithBot ENat) := calc
    _ ≤ ((n : ENat) : WithBot ENat) := by exact_mod_cast hm
    _ ≤ _ := hle.trans (by rw [WithBot.coe_natCast]; gcongr)
  generalize ringKrullDim (R ⧸ Q) = s at ht ⊢
  cases s with
  | bot => rw [← WithBot.coe_add, WithBot.bot_add] at ht; simp at ht
  | coe y =>
    rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at ht
    rw [WithBot.coe_le_coe]
    exact (ENat.add_le_add_iff_right (by simp)).mp ht

private lemma ne_maximal [CommRing R] [IsLocalRing R] (H : Ideal R) {n : ℕ} (hn : 0 < n)
    (hD : ((n : ENat) : WithBot ENat) ≤ ringKrullDim (R ⧸ H)) :
    H.radical ≠ IsLocalRing.maximalIdeal R := by
  intro he
  have hh : ringKrullDim (R ⧸ H) = ringKrullDim (R ⧸ IsLocalRing.maximalIdeal R) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical H, he]
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  rw [hh, ringKrullDim_eq_zero_of_field] at hD
  exact hn.not_ge (by exact_mod_cast hD)

end WOLocal

private theorem woLocal (g t o : ℕ) (hg : 1 < g) (hto : o + 2*(g-1) ≤ t) : (by
  classical
  exact
          ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
            (d : ℕ) (base : Fin d → R) (I : Ideal R) (N : ℕ),
            let m := IsLocalRing.maximalIdeal R
            let J₀ := m * I ⊔ m ^ N
            let dim := fun r : ℕ => ((r : ENat) : WithBot ENat)
            ringKrullDim R = dim (d+t) →
            (∀ i, base i ∈ m) → I ≤ m^2 ⊔ Ideal.span (Set.range base) →
            0 < N → I ⊓ m^N ≤ m*I →
            ∀ obs : Fin o → R, (∀ i, obs i ∈ I ⊔ J₀) →
              (∀ J : Ideal R, J₀ ≤ J → J ≤ I ⊔ J₀ → (∀ i, obs i ∈ J) →
                ∃ f : R →+* (R ⧸ J), I ≤ RingHom.ker f ∧
                  (∀ i, f (base i) = Ideal.Quotient.mk J (base i)) ∧
                  ∀ x, f x - Ideal.Quotient.mk J x ∈ Ideal.map (Ideal.Quotient.mk J) I) →
              (∃ z : Fin o → R, I = Ideal.span (Set.range z)) ∧
              dim (d + 2*(g-1)) ≤ ringKrullDim (R ⧸ I) ∧
              ∀ graph : Fin d → R, (∀ i, graph i ∈ m) →
                let H := I ⊔ Ideal.span (Set.range graph)
                dim (2*(g-1)) ≤ ringKrullDim (R ⧸ H) ∧ H.radical ≠ m) := by

  classical
  intro R _ _ _ d base I N m J₀ dim hr hb hI _ hcut obs hobs hsolve
  have hIm : I ≤ m := by
    apply hI.trans
    refine sup_le (by rw [pow_two]; exact Ideal.mul_le_left) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact hb i
  let J := J₀ ⊔ Ideal.span (Set.range obs)
  have hJ : J ≤ I ⊔ J₀ := by
    refine sup_le le_sup_right (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact hobs i
  have hJ₀ : J₀ ≤ J := le_sup_left
  obtain ⟨f, hker, hbase, hdiff⟩ := hsolve J hJ₀ hJ (fun i =>
    (show Ideal.span (Set.range obs) ≤ J from le_sup_right)
      (Ideal.subset_span (Set.mem_range_self i)))
  have hIJ : I ≤ J :=
    WOLocal.agree base hb hI hIm (le_sup_left.trans hJ₀) f hker hbase hdiff
  choose z hz y hy he using fun i => Submodule.mem_sup.mp (hobs i)
  let S := Ideal.span (Set.range z)
  have hS : S ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i
  have hobsS : Ideal.span (Set.range obs) ≤ S ⊔ J₀ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨z i, Ideal.subset_span (Set.mem_range_self i), y i, hy i, he i⟩
  have hS' : I ≤ S ⊔ m * I ⊔ m ^ N := by
    rw [sup_assoc]
    exact hIJ.trans (sup_le le_sup_right hobsS)
  have hnak : I ≤ S ⊔ m * I := by
    intro x hx
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.mp (hS' hx)
    have hai : a ∈ I := (sup_le hS Ideal.mul_le_right : S ⊔ m * I ≤ I) ha
    have hbi : b ∈ I := (I.add_mem_iff_right hai).mp hx
    have hbI : b ∈ m * I := hcut ⟨hbi, hb'⟩
    exact (S ⊔ m * I).add_mem ha ((le_sup_right : m * I ≤ S ⊔ m * I) hbI)
  have heq : I = Ideal.span (Set.range z) := by
    have hjac : m ≤ Ring.jacobson R := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
      (IsNoetherian.noetherian I) hjac hnak) hS
  have hrI : I.spanFinrank ≤ o := by
    rw [heq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)).trans
      (WOLocal.ncard z)
  refine ⟨⟨z, heq⟩, WOLocal.lower I hIm hrI hr (by omega), ?_⟩
  intro graph hg' H
  have hHm : H ≤ m := by
    refine sup_le hIm (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact hg' i
  have hrH : H.spanFinrank ≤ o + d := by
    dsimp only [H]
    rw [heq, ← Ideal.span_union]
    apply (Submodule.spanFinrank_span_le_ncard_of_finite
      ((Set.finite_range z).union (Set.finite_range graph))).trans
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (WOLocal.ncard z) (WOLocal.ncard graph))
  have hD : dim (2*(g-1)) ≤ ringKrullDim (R ⧸ H) :=
    WOLocal.lower H hHm hrH hr (by omega)
  exact ⟨hD, WOLocal.ne_maximal H (n := 2*(g-1)) (by omega) hD⟩


theorem Conjectures.LanglandsBridges.WhittakerOpenOrbitExcessDimension : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p], 0 < p →
      ∀ (n g : ℕ) (a b : Fin n → ℕ) (F : Fin n → MvPolynomial (Fin n) k),
        1 < g → (∀ i, 0 < a i ∧ 0 < b i) →
        (∀ i, MvPolynomial.IsWeightedHomogeneous a (F i) (b i)) →
        (∀ x : Fin n → k, ((∀ i, MvPolynomial.eval x (F i) = 0) → x = 0)) →
        (∃ v : Fin n → k, v ≠ 0 ∧ ∀ i,
          (∑ j, MvPolynomial.lcoeff k (Finsupp.single j 1) (F i) * v j) = 0) →
        ∀ h₀ h₁ : ℤ → ℕ,
          (∀ i, (h₀ i : ℤ) - h₁ i = (2*i-1)*((g : ℤ)-1)) →
          let sections := fun h : ℤ → ℕ => ∑ i, (h (1-(a i : ℤ)) + h (b i))
          let t := sections h₀
          let o := sections h₁
          (∑ i, a i) < (∑ i, b i) ∧ o + 2*(g-1) ≤ t ∧
          ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
            (d : ℕ) (base : Fin d → R) (I : Ideal R) (N : ℕ),
            let m := IsLocalRing.maximalIdeal R
            let J₀ := m * I ⊔ m ^ N
            let dim := fun r : ℕ => ((r : ENat) : WithBot ENat)
            ringKrullDim R = dim (d+t) →
            (∀ i, base i ∈ m) → I ≤ m^2 ⊔ Ideal.span (Set.range base) →
            0 < N → I ⊓ m^N ≤ m*I →
            ∀ obs : Fin o → R, (∀ i, obs i ∈ I ⊔ J₀) →
              (∀ J : Ideal R, J₀ ≤ J → J ≤ I ⊔ J₀ → (∀ i, obs i ∈ J) →
                ∃ f : R →+* (R ⧸ J), I ≤ RingHom.ker f ∧
                  (∀ i, f (base i) = Ideal.Quotient.mk J (base i)) ∧
                  ∀ x, f x - Ideal.Quotient.mk J x ∈ Ideal.map (Ideal.Quotient.mk J) I) →
              (∃ z : Fin o → R, I = Ideal.span (Set.range z)) ∧
              dim (d + 2*(g-1)) ≤ ringKrullDim (R ⧸ I) ∧
              ∀ graph : Fin d → R, (∀ i, graph i ∈ m) →
                let H := I ⊔ Ideal.span (Set.range graph)
                dim (2*(g-1)) ≤ ringKrullDim (R ⧸ H) ∧ H.radical ≠ m) := by

  classical
  intro k _ _ p _ hp n g a b F hg hab hF hzero hv h₀ h₁ hh sections t o
  have hw := woWeight k p hp n g a b F hg hab hF hzero hv
  have hs : o + 2*(g-1) ≤ t := woSections n g a b hg hw h₀ h₁ hh
  exact ⟨hw, hs, woLocal g t o hg hs⟩
