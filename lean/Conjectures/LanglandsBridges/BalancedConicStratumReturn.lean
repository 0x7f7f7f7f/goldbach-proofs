import Mathlib

private theorem bcRoots {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] (h : ℕ) (hh : 0 < h) :
    let Q := 2^h
    (∀ c : k, {y : k | y^Q = y + c}.Finite ∧ Nat.card {y : k // y^Q = y + c} = Q) ∧
    ({x : k | x^Q = x ∧ x ≠ 0}.Finite ∧ Nat.card {x : k // x^Q = x ∧ x ≠ 0} = Q-1) ∧
    (∀ x : k, x^Q = x → x ≠ 0 → ∀ tw : Bool,
      let R := {y : k | y^Q = y + (if tw then x^2 else 0) ∧ y ≠ 0 ∧ y+x^2 ≠ 0}
      R.Finite ∧ Nat.card ↥R = if tw then Q else Q-2) := by
  classical
  intro Q
  have hQ : 1 < Q := Nat.one_lt_pow hh.ne' (by decide)
  have hQ₀ : 0 < Q := lt_trans Nat.zero_lt_one hQ
  have root (c : k) : {y : k | y^Q = y + c}.Finite ∧
      {y : k | y^Q = y + c}.ncard = Q := by
    let p : Polynomial k := Polynomial.X^Q - Polynomial.X - Polynomial.C c
    have hdeg : p.natDegree = Q := by
      unfold p
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow_sub_X hQ]
    have hp : p ≠ 0 := by
      intro he
      rw [he, Polynomial.natDegree_zero] at hdeg
      exact hQ₀.ne hdeg
    have hsep : p.Separable := by
      refine ⟨1, p - 1, ?_⟩
      have hcast : (Q : k) = 0 :=
        (CharP.cast_eq_zero_iff k 2 Q).mpr (dvd_pow_self 2 hh.ne')
      have hder : Polynomial.derivative p = -1 := by
        simp [p, Polynomial.derivative_X_pow, hcast]
      rw [hder]
      ring
    have heq : {y : k | y^Q = y + c} = p.rootSet k := by
      ext y
      rw [Polynomial.mem_rootSet_of_ne hp]
      simp only [Set.mem_ofPred_eq, p, map_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_self_apply]
      rw [sub_eq_zero, sub_eq_iff_eq_add']
    rw [heq]
    refine ⟨p.rootSet_finite k, ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hdeg]
  have nz : {x : k | x^Q = x ∧ x ≠ 0}.Finite ∧
      {x : k | x^Q = x ∧ x ≠ 0}.ncard = Q - 1 := by
    have he : {x : k | x^Q = x ∧ x ≠ 0} = {x : k | x^Q = x + 0} \ {0} := by
      ext x
      simp
    rw [he, Set.ncard_sdiff_singleton_of_mem (by simp [zero_pow hQ₀.ne']), (root 0).2]
    exact ⟨(root 0).1.sdiff, rfl⟩
  refine ⟨root, nz, ?_⟩
  intro x hx hx₀ tw R
  change R.Finite ∧ R.ncard = _
  have hx₂ : x^2 ≠ 0 := pow_ne_zero _ hx₀
  cases tw with
  | false =>
    have he : R = {y : k | y^Q = y ∧ y ≠ 0} \ {x^2} := by
      ext y
      simp [R, ← eq_neg_iff_add_eq_zero, CharTwo.neg_eq, and_assoc]
    have hm : x^2 ∈ {y : k | y^Q = y ∧ y ≠ 0} :=
      ⟨by rw [pow_right_comm, hx], hx₂⟩
    rw [he, Set.ncard_sdiff_singleton_of_mem hm, nz.2]
    exact ⟨nz.1.sdiff, rfl⟩
  | true =>
    have he : R = {y : k | y^Q = y + x^2} := by
      ext y
      simp only [R, Set.mem_ofPred_eq, ite_true]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have hy : y ≠ 0 := by
        intro he
        rw [he, zero_pow hQ₀.ne', zero_add] at h
        exact hx₂ h.symm
      exact ⟨hy, h ▸ pow_ne_zero Q hy⟩
    rw [he]
    exact root _

private theorem bcTrace {E I : Type} [Field E] [CharZero E] [Fintype I]
    (good : I → Prop) (move : I → I) (hm : ∀ z, good z → good (move z))
    (l a o : ℕ) (T : Matrix (Fin l) (Fin l) E) (B : Matrix (Fin a) (Fin a) E)
    (F : Module.End E (Fin o → E)) (col : Fin l → Fin a → I → Fin o → E)
    (hz : ∀ x y z, ¬good z → col x y z = 0)
    (hi : LinearIndependent E (fun u : Fin l × Fin a × {z : I // good z} =>
      col u.1 u.2.1 u.2.2.val))
    (hs : Submodule.span E (Set.range (fun u : Fin l × Fin a × I =>
      col u.1 u.2.1 u.2.2)) = ⊤)
    (hf : ∀ x y z, F (col x y z) = ∑ x', ∑ y', (T x' x * B y' y) • col x' y' (move z)) :
    LinearMap.trace E (Fin o → E) F =
      T.trace * B.trace * (Nat.card {z : I // good z ∧ move z = z} : E) := by
  classical
  let G := {z : I // good z}
  let J := Fin l × Fin a × G
  let v : J → Fin o → E := fun j => col j.1 j.2.1 j.2.2.val
  have hsp : ⊤ ≤ Submodule.span E (Set.range v) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y, z⟩, rfl⟩
    change col x y z ∈ Submodule.span E (Set.range v)
    by_cases h : good z
    · exact Submodule.subset_span ⟨(x, y, ⟨z, h⟩), rfl⟩
    · rw [hz x y z h]
      exact Submodule.zero_mem _
  let b : Module.Basis J E (Fin o → E) := Module.Basis.mk hi hsp
  have hb (j : J) : b j = v j := Module.Basis.mk_apply _ _ _
  have hc (i j : J) : b.coord i (v j) = if j = i then 1 else 0 := by
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  -- Only the fixed good indices can contribute diagonal terms.
  have hd (x : Fin l) (y : Fin a) (z : G) :
      LinearMap.toMatrix b b F (x,y,z) (x,y,z) =
      T x x * B y y * (if move z.val = z.val then 1 else 0) := by
    let z' : G := ⟨move z.val, hm _ z.property⟩
    rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, hb]
    change b.coord (x,y,z) (F (col x y z.val)) = _
    rw [hf]
    simp only [map_sum, map_smul]
    change (∑ i, ∑ j, (T i x * B j y) • b.coord (x,y,z) (v (i,j,z'))) = _
    by_cases h : move z.val = z.val
    · have h' : z' = z := Subtype.ext h
      simp [hc, J, Prod.mk.injEq, h', h, ite_and, Finset.sum_ite_irrel]
    · have h' : z' ≠ z := fun he => h (congrArg Subtype.val he)
      simp [hc, J, Prod.mk.injEq, h', h]
  have hfix : (∑ z : G, if move z.val = z.val then (1 : E) else 0) =
      (Nat.card {z : I // good z ∧ move z = z} : E) := by
    rw [Finset.sum_boole, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      good (fun z => move z = z)), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [LinearMap.trace_eq_matrix_trace E b]
  change (∑ j : J, LinearMap.toMatrix b b F j j) =
    (∑ x, T x x) * (∑ y, B y y) * _
  unfold J
  simp only [Fintype.sum_prod_type, hd, ← Finset.mul_sum, hfix, ← Finset.sum_mul]

private theorem bcSeq {k : Type} [Zero k] (m Q W : ℕ) (F : ℕ → Set k) (L : Set k)
    (hF : ∀ i, (F i).Finite ∧ Nat.card ↥(F i) = Q)
    (h0 : ∀ i, m ≤ i → (0 : k) ∈ F i)
    (hL : 0 < m → (F (m-1) ∩ L).Finite ∧ Nat.card ↥(F (m-1) ∩ L) = W) :
    let S := {x : ℕ → k | (∀ i, m ≤ i → x i = 0) ∧ (0 < m → x (m-1) ∈ L) ∧ ∀ i, x i ∈ F i}
    S.Finite ∧ Nat.card ↥S = if m = 0 then 1 else Q^(m-1) * W := by
  intro S
  by_cases hm : m = 0
  · have hs : S = {(0 : ℕ → k)} := by
      ext x
      constructor
      · intro hx
        exact funext fun i => hx.1 i (by omega)
      · rintro (rfl : x = 0)
        exact ⟨fun _ _ => rfl, fun h => by omega, fun i => h0 i (by omega)⟩
    rw [hs, ite_eq_left hm]
    exact ⟨Set.finite_singleton _, by simp⟩
  have hp : 0 < m := Nat.pos_of_ne_zero hm
  let Y := (i : Fin (m-1)) → ↥(F i.val)
  let Z := ↥(F (m-1) ∩ L)
  have hY (i : Fin (m-1)) : Finite ↥(F i.val) := (hF i.val).1.to_subtype
  have : Finite Y := by unfold Y; infer_instance
  have : Finite Z := (hL hp).1.to_subtype
  let f : S → Y × Z := fun x =>
    (fun i => ⟨x.val i.val, x.property.2.2 _⟩,
      ⟨x.val (m-1), x.property.2.2 _, x.property.2.1 hp⟩)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases h₁ : i < m-1
    · exact congrArg (fun t : Y × Z => (t.1 ⟨i, h₁⟩).val) h
    by_cases h₂ : i = m-1
    · subst i
      exact congrArg (fun t : Y × Z => t.2.val) h
    exact (x.property.1 i (by omega)).trans (y.property.1 i (by omega)).symm
  have hs : Function.Surjective f := by
    rintro ⟨y,z⟩
    let x (i : ℕ) := if h : i < m-1 then (y ⟨i,h⟩).val else if i = m-1 then z.val else 0
    have hx : x ∈ S := by
      refine ⟨fun i hi => ?_, fun _ => ?_, fun i => ?_⟩
      · simp [x, show ¬ i < m-1 by omega, show i ≠ m-1 by omega]
      · simpa [x] using z.property.2
      · unfold x
        split_ifs with h₁ h₂
        · exact (y ⟨i,h₁⟩).property
        · subst i
          exact z.property.1
        · exact h0 i (by omega)
    refine ⟨⟨x,hx⟩, Prod.ext ?_ ?_⟩
    · funext i
      apply Subtype.ext
      change x i.val = (y i).val
      simp [x, i.isLt]
    · apply Subtype.ext
      change x (m-1) = z.val
      simp [x]
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hi), ?_⟩
  rw [ite_eq_right hm, Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_prod]
  have hc : Nat.card Y = Q^(m-1) := by
    unfold Y
    rw [Nat.card_pi]
    simp [fun i => (hF i).2]
  rw [hc, show Nat.card Z = W from (hL hp).2]

private theorem bcCount {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    (h m s : ℕ) (tw : Bool) (hh : 0 < h) (hm : 0 < m) (hs : 2*s ≤ m) :
    let Q := 2^h
    let pts := {p : (ℕ → k) × (ℕ → k) |
      (∀ i, (s ≤ i → p.1 i = 0) ∧ (m ≤ i → p.2 i = 0)) ∧
      (0 < s → p.1 (s-1) ≠ 0) ∧ p.2 (m-1) ≠ 0 ∧
      (2*s = m → p.2 (m-1) + p.1 (s-1)^2 ≠ 0) ∧
      ∀ i : ℕ, p.1 i ^ Q = p.1 i ∧
        p.2 i ^ Q = p.2 i + (if tw = true ∧ i % 2 = 1 then p.1 (i/2)^2 else 0)}
    let count := if s = 0 then Q ^ (m-1) * (Q-1)
      else if 2*s < m then Q ^ (m+s-2) * (Q-1)^2
      else Q ^ (m+s-2) * (Q-1) * (if tw then Q else Q-2)
    pts.Finite ∧ Nat.card ↥pts = count := by
  classical
  intro Q pts count
  obtain ⟨roots, nz, last⟩ := bcRoots (k := k) h hh
  have hq : 0 < Q := pow_pos (by decide) _
  let X := {x : ℕ → k | (∀ i, s ≤ i → x i = 0) ∧
    (0 < s → x (s-1) ≠ 0) ∧ ∀ i, x i ^ Q = x i}
  have hX : X.Finite ∧ Nat.card ↥X = if s = 0 then 1 else Q^(s-1) * (Q-1) := by
    apply bcSeq s Q (Q-1) (fun _ => {x : k | x^Q = x}) {x : k | x ≠ 0}
    · intro i
      have ht := roots 0
      simp only [add_zero] at ht
      exact ht
    · intro i _
      exact zero_pow hq.ne'
    · exact fun _ => nz
  let shift (x : ℕ → k) (i : ℕ) : k :=
    if tw = true ∧ i % 2 = 1 then x (i/2)^2 else 0
  let Y := fun x : ℕ → k => {y : ℕ → k | (∀ i, m ≤ i → y i = 0) ∧
    (0 < m → y (m-1) ≠ 0 ∧ (2*s = m → y (m-1) + x (s-1)^2 ≠ 0)) ∧
    ∀ i, y i ^ Q = y i + shift x i}
  let W := if 2*s < m then Q-1 else if tw then Q else Q-2
  have hY (x : ↥X) : (Y x.1).Finite ∧ Nat.card ↥(Y x.1) = Q^(m-1) * W := by
    rw [← show (if m = 0 then 1 else Q^(m-1) * W) = Q^(m-1) * W by simp [hm.ne']]
    apply bcSeq m Q W (fun i => {y : k | y^Q = y + shift x.1 i})
      {y : k | y ≠ 0 ∧ (2*s = m → y + x.1 (s-1)^2 ≠ 0)}
    · exact fun i => roots _
    · intro i hi
      change (0 : k)^Q = 0 + shift x.1 i
      simp [zero_pow hq.ne', shift, x.2.1 (i/2) (by omega)]
    · intro _
      by_cases hlt : 2*s < m
      · have he : shift x.1 (m-1) = 0 := by
          simp [shift, x.2.1 ((m-1)/2) (by omega)]
        have hl : {y : k | y^Q = y + shift x.1 (m-1)} ∩
            {y : k | y ≠ 0 ∧ (2*s = m → y + x.1 (s-1)^2 ≠ 0)} =
            {y : k | y^Q = y ∧ y ≠ 0} := by
          ext z
          simp [he, hlt.ne]
        rw [hl, show W = Q-1 from ite_eq_left hlt]
        exact nz
      · have heq : 2*s = m := by omega
        have he : shift x.1 (m-1) = (if tw then x.1 (s-1)^2 else 0) := by
          simp [shift, show (m-1) % 2 = 1 by omega, show (m-1)/2 = s-1 by omega]
        have hl : {y : k | y^Q = y + shift x.1 (m-1)} ∩
            {y : k | y ≠ 0 ∧ (2*s = m → y + x.1 (s-1)^2 ≠ 0)} =
            {y : k | y^Q = y + (if tw then x.1 (s-1)^2 else 0) ∧ y ≠ 0 ∧
              y + x.1 (s-1)^2 ≠ 0} := by
          ext z
          simp [he, heq]
        rw [hl, show W = (if tw then Q else Q-2) from ite_eq_right hlt]
        exact last _ (x.2.2.2 _) (x.2.2.1 (by omega)) tw
  let e : ↥pts ≃ Σ x : ↥X, ↥(Y x.1) :=
    { toFun := fun p =>
        ⟨⟨p.1.1, fun i => (p.2.1 i).1, p.2.2.1, fun i => (p.2.2.2.2.2 i).1⟩,
         ⟨p.1.2, fun i => (p.2.1 i).2, fun _ => ⟨p.2.2.2.1, p.2.2.2.2.1⟩,
           fun i => (p.2.2.2.2.2 i).2⟩⟩
      invFun := fun p =>
        ⟨(p.1.1,p.2.1), fun i => ⟨p.1.2.1 i, p.2.2.1 i⟩, p.1.2.2.1,
         (p.2.2.2.1 hm).1, (p.2.2.2.1 hm).2, fun i => ⟨p.1.2.2.2 i,p.2.2.2.2 i⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let instX : Fintype ↥X := hX.1.fintype
  let instY : ∀ x : ↥X, Finite ↥(Y x.1) := fun x => (hY x).1.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm), ?_⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fun x => (hY x).2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, hX.2]
  by_cases h0 : s = 0
  · simp [count, W, h0, hm]
  · have he : m+s-2 = (m-1)+(s-1) := by omega
    unfold count W
    rw [ite_eq_right h0, ite_eq_right h0, he, pow_add]
    split <;> ring

theorem Conjectures.LanglandsBridges.BalancedConicStratumReturn : (by
  classical
  exact
    ∀ (k E A : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      [Field E] [CharZero E] [Fintype A] [Nonempty A]
      (f : ℕ) (m s d : A → ℕ) (tw : A → Bool)
      (τ : ∀ v, Equiv.Perm (Fin (d v))),
      0 < f → (∀ v, 0 < m v ∧ 2 * s v ≤ m v ∧ 0 < d v) →
      (∀ v, ∀ i j : Fin (d v), ∃ n : ℕ, (τ v ^ n) i = j) →
      let Q : A → ℕ := fun v => 2 ^ (f * d v)
      let pts := fun v : A =>
        {p : (ℕ → k) × (ℕ → k) |
          (∀ i, (s v ≤ i → p.1 i = 0) ∧ (m v ≤ i → p.2 i = 0)) ∧
          (0 < s v → p.1 (s v-1) ≠ 0) ∧ p.2 (m v-1) ≠ 0 ∧
          (2*s v = m v → p.2 (m v-1) + p.1 (s v-1)^2 ≠ 0) ∧
          ∀ i : ℕ, p.1 i ^ Q v = p.1 i ∧
            p.2 i ^ Q v = p.2 i +
              (if tw v = true ∧ i % 2 = 1 then p.1 (i/2)^2 else 0)}
      let count := fun v : A =>
        if s v = 0 then Q v ^ (m v-1) * (Q v-1)
        else if 2*s v < m v then Q v ^ (m v+s v-2) * (Q v-1)^2
        else Q v ^ (m v+s v-2) * (Q v-1) * (if tw v then Q v else Q v-2)
      let P := fun v : A => Fin 3 → Fin (m v+1)
      let valid := fun (v : A) (p : P v) =>
        (p 0).val + 2*(p 1).val + 3*(p 2).val = m v ∧
        s v ≤ (p 1).val + 2*(p 2).val
      let b := fun v => (Finset.univ.filter (valid v)).card
      let I := (v : A) → Fin (d v) → P v
      let good := fun x : I => ∀ v j, valid v (x v j)
      let move := fun (x : I) (v : A) (j : Fin (d v)) => x v (τ v j)
      let Op := fun n : ℕ => Matrix (Fin n) (Fin n) E
      let V := fun n : ℕ => Fin n → E
      let sign := fun i : Bool => if i then (-1 : E) else 1
      ∀ (l a : Bool → ℕ) (o : Bool → Bool → ℕ)
        (T : ∀ i, Op (l i)) (B : ∀ j, Op (a j))
        (F : ∀ i j, Module.End E (V (o i j)))
        (col : ∀ i j, Fin (l i) → Fin (a j) → I → V (o i j)),
        let trT := ∑ i : Bool, sign i * (T i).trace
        let trF := ∑ i : Bool, ∑ j : Bool,
          sign i * sign j * LinearMap.trace E (V (o i j)) (F i j)
        let fact := fun v => b v * count v
        (∑ j : Bool, sign j * (B j).trace) =
          (((∏ v, Nat.card ↥(pts v)) : ℕ) : E) →
        (∀ i j,
          (∀ x y z, (¬good z → col i j x y z = 0)) ∧
          LinearIndependent E (fun u : Fin (l i) × Fin (a j) × {z : I // good z} =>
            col i j u.1 u.2.1 u.2.2.val) ∧
          Submodule.span E (Set.range (fun u : Fin (l i) × Fin (a j) × I =>
            col i j u.1 u.2.1 u.2.2)) = ⊤ ∧
          ∀ x y z, F i j (col i j x y z) =
            ∑ x', ∑ y', (T i x' x * B j y' y) • col i j x' y' (move z)) →
        (∀ v, (pts v).Finite ∧ Nat.card ↥(pts v) = count v) ∧
        trF = trT * ∏ v, (fact v : E) ∧
        (trT ≠ 0 → (∀ v, fact v ≠ 0) → trF ≠ 0)) := by
  classical
  intro k E A _ _ _ _ _ _ _ f m s d tw τ hf hms ht Q pts count P valid b I good move
    Op V sign l a o T B F col trT trF fact hB hcol
  have hc (v : A) : (pts v).Finite ∧ Nat.card ↥(pts v) = count v :=
    bcCount (k := k) (f * d v) (m v) (s v) (tw v) (Nat.mul_pos hf (hms v).2.2) (hms v).1 (hms v).2.1
  let j₀ := fun v => (⟨0, (hms v).2.2⟩ : Fin (d v))
  have hmove (z : I) (hz : good z) : good (move z) := fun v j => hz v (τ v j)
  have hconst (z : I) (hz : move z = z) (v : A) (j : Fin (d v)) :
      z v (j₀ v) = z v j := by
    obtain ⟨n, rfl⟩ := ht v (j₀ v) j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (congrFun (congrFun hz v) ((τ v ^ n) (j₀ v))).symm
  have hcard : Nat.card {z : I // good z ∧ move z = z} = ∏ v, b v := by
    let e : {z : I // good z ∧ move z = z} ≃ ((v : A) → {x : P v // valid v x}) :=
      { toFun := fun z v => ⟨z.1 v (j₀ v), z.2.1 _ _⟩
        invFun := fun x => ⟨fun v _ => (x v).1, fun v _ => (x v).2, rfl⟩
        left_inv := fun z => Subtype.ext (funext fun v => funext (hconst z.1 z.2.2 v))
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_pi]
    exact Finset.prod_congr rfl fun v _ => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htr (i j : Bool) : LinearMap.trace E (V (o i j)) (F i j) =
      (T i).trace * (B j).trace * ((∏ v, b v : ℕ) : E) := by
    obtain ⟨hz, hi, hs, he⟩ := hcol i j
    rw [← hcard]
    exact bcTrace good move hmove (l i) (a j) (o i j) (T i) (B j) (F i j) (col i j)
      hz hi hs he
  have hall : trF = trT * ∏ v, (fact v : E) := by
    calc
      trF = trT * (∑ j : Bool, sign j * (B j).trace) * ((∏ v, b v : ℕ) : E) := by
        unfold trF trT
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [htr]
        ring
      _ = _ := by
        rw [hB]
        simp only [fact, fun v => (hc v).2, Nat.cast_prod, Nat.cast_mul, Finset.prod_mul_distrib]
        ring
  refine ⟨hc, hall, fun ht hf => ?_⟩
  rw [hall]
  exact mul_ne_zero ht (Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (hf v))
