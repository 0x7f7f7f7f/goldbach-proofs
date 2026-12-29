import Mathlib

theorem Conjectures.MatmulRank.SixtyLevelCyclicFlatteningCertificate : (∀ (R : Type) [CommRing R], (∃ (U : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 367 × Fin 331 × Fin 271)) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 367) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 331) → R) (V : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 367 × Fin 331 × Fin 271)) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 331) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 271) → R) (W : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 367 × Fin 331 × Fin 271)) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 367) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 271) → R), Fintype.card (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 367 × Fin 331 × Fin 271)) = 3873036492283 ∧ ∀ (i i' : (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 367)) (j j' : (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 331)) (k k' : (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 271)), (∑ q : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 367 × Fin 331 × Fin 271)), U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 331 × Fin 271 × Fin 367)) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 331) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 271) → R) (V : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 331 × Fin 271 × Fin 367)) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 271) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 367) → R) (W : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 331 × Fin 271 × Fin 367)) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 331) → (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 367) → R), Fintype.card (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 331 × Fin 271 × Fin 367)) = 3873036492283 ∧ ∀ (i i' : (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 331)) (j j' : (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 271)) (k k' : (((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) × Fin 367)), (∑ q : (((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) × (Fin 331 × Fin 271 × Fin 367)), U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ 3873036492283 < 8629850472448 ∧ 497569792 ≤ 3873036492283 ∧ 3873036492283 < 8629850472448 ∧ 497569792 ≤ 3873036492283) ∧ (∀ (𝕜 : Type) [Field 𝕜], ∀ (m n p r : ℕ), 0 < m → 0 < n → 0 < p → ∀ (U : Fin r → Fin m → Fin n → 𝕜) (V : Fin r → Fin n → Fin p → 𝕜) (W : Fin r → Fin m → Fin p → 𝕜), (∀ (i i' : Fin m) (j j' : Fin n) (k k' : Fin p), (∑ q : Fin r, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → m * n ≤ r ∧ n * p ≤ r ∧ m * p ≤ r) ∧ (∀ (R S T U V W X Y Z Q L M N O P H I J K F G H D E AA AB AC AD AE AF AG AH AI AJ AK AL AM AN AO AP AQ AR AS AT AU AV AW AX AY AZ BA BB BC BD BE BF BG BH BI BJ BK : Type) [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing V] [CommRing W] [CommRing X] [CommRing Y] [CommRing Z] [CommRing Q] [CommRing L] [CommRing M] [CommRing N] [CommRing O] [CommRing P] [CommRing H] [CommRing I] [CommRing J] [CommRing K] [CommRing F] [CommRing G] [CommRing H] [CommRing D] [CommRing E] [CommRing AA] [CommRing AB] [CommRing AC] [CommRing AD] [CommRing AE] [CommRing AF] [CommRing AG] [CommRing AH] [CommRing AI] [CommRing AJ] [CommRing AK] [CommRing AL] [CommRing AM] [CommRing AN] [CommRing AO] [CommRing AP] [CommRing AQ] [CommRing AR] [CommRing AS] [CommRing AT] [CommRing AU] [CommRing AV] [CommRing AW] [CommRing AX] [CommRing AY] [CommRing AZ] [CommRing BA] [CommRing BB] [CommRing BC] [CommRing BD] [CommRing BE] [CommRing BF] [CommRing BG] [CommRing BH] [CommRing BI] [CommRing BJ] [CommRing BK], ∀ (f : R →+* S) (g : S →+* T) (h : T →+* U) (l : U →+* V) (t : V →+* W) (u : W →+* X) (v : X →+* Y) (x : Y →+* Z) (y : Z →+* Q) (z : Q →+* L) (w : L →+* M) (d : M →+* N) (e : N →+* O) (a : O →+* P) (c : P →+* H) (b : H →+* I) (o : I →+* J) (s : J →+* K) (aa : K →+* F) (bb : F →+* G) (cc : G →+* H) (dd : H →+* D) (ee : D →+* E) (ff : E →+* AA) (gg : AA →+* AB) (hh : AB →+* AC) (ii : AC →+* AD) (jj : AD →+* AE) (kk : AE →+* AF) (ll : AF →+* AG) (mm : AG →+* AH) (nn : AH →+* AI) (oo : AI →+* AJ) (pp : AJ →+* AK) (qq : AK →+* AL) (rr : AL →+* AM) (ss : AM →+* AN) (tt : AN →+* AO) (uu : AO →+* AP) (vv : AP →+* AQ) (ww : AQ →+* AR) (xx : AR →+* AS) (yy : AS →+* AT) (zz : AT →+* AU) (aaa : AU →+* AV) (bbb : AV →+* AW) (ccc : AW →+* AX) (ddd : AX →+* AY) (eee : AY →+* AZ) (fff : AZ →+* BA) (ggg : BA →+* BB) (hhh : BB →+* BC) (iii : BC →+* BD) (jjj : BD →+* BE) (kkk : BE →+* BF) (lll : BF →+* BG) (mmm : BG →+* BH) (nnn : BH →+* BI) (ooo : BI →+* BJ) (ppp : BJ →+* BK), ∀ (m n p r : ℕ), (∃ (A : Fin r → Fin m → Fin n → R) (B : Fin r → Fin n → Fin p → R) (C : Fin r → Fin m → Fin p → R), ∀ (i i' : Fin m) (j j' : Fin n) (k k' : Fin p), (∑ q : Fin r, A q i j * B q j' k * C q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → (∃ (A : Fin r → Fin n → Fin p → BK) (B : Fin r → Fin p → Fin m → BK) (C : Fin r → Fin n → Fin m → BK), ∀ (i i' : Fin n) (j j' : Fin p) (k k' : Fin m), (∑ q : Fin r, A q i j * B q j' k * C q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0)) := by
  have hcyc : ∀ (R : Type) [CommRing R] (α β γ ρ : Type) [Fintype ρ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (U : ρ → α → β → R) (V : ρ → β → γ → R) (W : ρ → α → γ → R),
      (∀ (i i' : α) (j j' : β) (k k' : γ),
        (∑ q : ρ, U q i j * V q j' k * W q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
      ∃ (U' : ρ → β → γ → R) (V' : ρ → γ → α → R) (W' : ρ → β → α → R),
      ∀ (i i' : β) (j j' : γ) (k k' : α),
        (∑ q : ρ, U' q i j * V' q j' k * W' q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
    intro R _ α β γ ρ _ _ _ _ U V W h
    refine ⟨fun q i j => V q i j, fun q j k => W q k j, fun q i k => U q k i, ?_⟩
    intro i i' j j' k k'
    have hsum : (∑ q : ρ, V q i j * W q k j' * U q k' i') =
        ∑ q : ρ, U q k' i' * V q i j * W q k j' :=
      Finset.sum_congr rfl fun q _ => by ring
    rw [hsum, h k' k i' i j j']
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk, eq_comm]
  have hcyc : ∀ (R : Type) [CommRing R] (α β γ ρ : Type) [Fintype ρ]
      [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (U : ρ → α → β → R) (V : ρ → β → γ → R) (W : ρ → α → γ → R),
      (∀ (i i' : α) (j j' : β) (k k' : γ),
        (∑ q : ρ, U q i j * V q j' k * W q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
      ∃ (U' : ρ → β → γ → R) (V' : ρ → γ → α → R) (W' : ρ → β → α → R),
      ∀ (i i' : β) (j j' : γ) (k k' : α),
        (∑ q : ρ, U' q i j * V' q j' k * W' q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
    intro R _ α β γ ρ _ _ _ _ U V W h
    refine ⟨fun q i j => V q i j, fun q j k => W q k j,
      fun q i k => U q k i, ?_⟩
    intro i i' j j' k k'
    have hsum : (∑ q : ρ, V q i j * W q k j' * U q k' i') =
        ∑ q : ρ, U q k' i' * V q i j * W q k j' :=
      Finset.sum_congr rfl fun q _ => by ring
    rw [hsum, h k' k i' i j j']
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    obtain ⟨U2, V2, W2, h2⟩ : ∃ (U V W : Fin 7 → Fin 2 → Fin 2 → R),
        ∀ (i i' j j' k k' : Fin 2), (∑ q : Fin 7, U q i j * V q j' k * W q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0 :=
      ⟨fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 2 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 0 ∧ j = 1) then 1 else if (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 0 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 1 ∧ j = 1) ∨ (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 5 ∧ i = 0 ∧ j = 1) ∨ (q = 6 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then 1 else if (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 1) ∨ (q = 6 ∧ i = 0 ∧ j = 0) then 1 else if (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) then -1 else 0, by
        intro i i' j j' k k'
        fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
          fin_cases k <;> fin_cases k' <;>
          simp (config := {decide := true}) [Fin.sum_univ_seven]⟩
    have hnaive : ∀ (α β γ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β] [Fintype γ],
        ∃ (U : (α × β × γ) → α → β → R) (V : (α × β × γ) → β → γ → R)
          (W : (α × β × γ) → α → γ → R),
        ∀ (i i' : α) (j j' : β) (k k' : γ),
          (∑ q : α × β × γ, U q i j * V q j' k * W q i' k') =
            if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
      intro α β γ _ _ _ _ _ _
      refine ⟨fun q i j => if q.1 = i ∧ q.2.1 = j then 1 else 0,
        fun q j k => if q.2.1 = j ∧ q.2.2 = k then 1 else 0,
        fun q i k => if q.1 = i ∧ q.2.2 = k then 1 else 0, ?_⟩
      intro i i' j j' k k'
      have hsingle : (∑ q : α × β × γ,
            (if q.1 = i ∧ q.2.1 = j then (1 : R) else 0) *
            (if q.2.1 = j' ∧ q.2.2 = k then 1 else 0) *
            (if q.1 = i' ∧ q.2.2 = k' then 1 else 0)) =
          (if (i, j, k).1 = i ∧ (i, j, k).2.1 = j then (1 : R) else 0) *
          (if (i, j, k).2.1 = j' ∧ (i, j, k).2.2 = k then 1 else 0) *
          (if (i, j, k).1 = i' ∧ (i, j, k).2.2 = k' then 1 else 0) := by
        apply Finset.sum_eq_single (i, j, k)
        · intro q _ hq
          by_cases h1 : q.1 = i ∧ q.2.1 = j
          · by_cases h2' : q.2.1 = j' ∧ q.2.2 = k
            · by_cases h3 : q.1 = i' ∧ q.2.2 = k'
              · exact absurd (Prod.ext h1.1 (Prod.ext h1.2 h2'.2)) hq
              · simp [ite_eq_right h3]
            · simp [ite_eq_right h2']
          · simp [ite_eq_right h1]
        · intro hmem
          exact absurd (Finset.mem_univ (i, j, k)) hmem
      rw [hsingle]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
        simp [hi, hj, hk]
    have hprod : ∀ (α1 α2 β1 β2 γ1 γ2 ρ σ : Type)
        [DecidableEq α1] [DecidableEq α2] [DecidableEq β1] [DecidableEq β2]
        [DecidableEq γ1] [DecidableEq γ2] [Fintype ρ] [Fintype σ]
        (U1 : ρ → α1 → β1 → R) (V1 : ρ → β1 → γ1 → R) (W1 : ρ → α1 → γ1 → R)
        (U2' : σ → α2 → β2 → R) (V2' : σ → β2 → γ2 → R) (W2' : σ → α2 → γ2 → R),
        (∀ (i i' : α1) (j j' : β1) (k k' : γ1),
          (∑ q : ρ, U1 q i j * V1 q j' k * W1 q i' k') =
            if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
        (∀ (i i' : α2) (j j' : β2) (k k' : γ2),
          (∑ q : σ, U2' q i j * V2' q j' k * W2' q i' k') =
            if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
        ∃ (U : (ρ × σ) → (α1 × α2) → (β1 × β2) → R)
          (V : (ρ × σ) → (β1 × β2) → (γ1 × γ2) → R)
          (W : (ρ × σ) → (α1 × α2) → (γ1 × γ2) → R),
        ∀ (i i' : α1 × α2) (j j' : β1 × β2) (k k' : γ1 × γ2),
          (∑ q : ρ × σ, U q i j * V q j' k * W q i' k') =
            if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
      intro α1 α2 β1 β2 γ1 γ2 ρ σ _ _ _ _ _ _ _ _ U1 V1 W1 U2' V2' W2' h1 h2'
      refine ⟨fun q i j => U1 q.1 i.1 j.1 * U2' q.2 i.2 j.2,
        fun q j k => V1 q.1 j.1 k.1 * V2' q.2 j.2 k.2,
        fun q i k => W1 q.1 i.1 k.1 * W2' q.2 i.2 k.2, ?_⟩
      intro i i' j j' k k'
      have hfact : (∑ q : ρ × σ,
            (U1 q.1 i.1 j.1 * U2' q.2 i.2 j.2) * (V1 q.1 j'.1 k.1 * V2' q.2 j'.2 k.2) *
              (W1 q.1 i'.1 k'.1 * W2' q.2 i'.2 k'.2)) =
          (∑ q : ρ, U1 q i.1 j.1 * V1 q j'.1 k.1 * W1 q i'.1 k'.1) *
          (∑ q : σ, U2' q i.2 j.2 * V2' q j'.2 k.2 * W2' q i'.2 k'.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro q1 _
        apply Finset.sum_congr rfl
        intro q2 _
        ring
      rw [hfact, h1 i.1 i'.1 j.1 j'.1 k.1 k'.1, h2' i.2 i'.2 j.2 j'.2 k.2 k'.2]
      by_cases ha : i.1 = i'.1 ∧ j.1 = j'.1 ∧ k.1 = k'.1 <;>
        by_cases hb : i.2 = i'.2 ∧ j.2 = j'.2 ∧ k.2 = k'.2 <;>
        simp [ha, hb, Prod.ext_iff, and_assoc, and_comm] <;>
        intro h1 h2 h3 h4 h5 h6 <;> exact absurd ⟨h1, h3, h5⟩ ha
    obtain ⟨U4, V4, W4, h4⟩ := hprod (Fin 2) (Fin 2) (Fin 2) (Fin 2)
      (Fin 2) (Fin 2) (Fin 7) (Fin 7) U2 V2 W2 U2 V2 W2 h2 h2
    obtain ⟨U8, V8, W8, h8⟩ := hprod (Fin 2) (Fin 2 × Fin 2) (Fin 2)
      (Fin 2 × Fin 2) (Fin 2) (Fin 2 × Fin 2) (Fin 7) (Fin 7 × Fin 7)
      U2 V2 W2 U4 V4 W4 h2 h4
    obtain ⟨U16, V16, W16, h16⟩ := hprod (Fin 2) (Fin 2 × Fin 2 × Fin 2)
      (Fin 2) (Fin 2 × Fin 2 × Fin 2) (Fin 2) (Fin 2 × Fin 2 × Fin 2)
      (Fin 7) (Fin 7 × Fin 7 × Fin 7) U2 V2 W2 U8 V8 W8 h2 h8
    obtain ⟨U32, V32, W32, h32⟩ := hprod (Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2)
      (Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2)
      (Fin 7) (Fin 7 × Fin 7 × Fin 7 × Fin 7) U2 V2 W2 U16 V16 W16 h2 h16
    obtain ⟨U64, V64, W64, h64⟩ := hprod (Fin 2 × Fin 2 × Fin 2)
      (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2)
      (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2)
      (Fin 2 × Fin 2 × Fin 2) (Fin 7 × Fin 7 × Fin 7)
      (Fin 7 × Fin 7 × Fin 7) U8 V8 W8 U8 V8 W8 h8 h8
    obtain ⟨Ua, Va, Wa, ha⟩ := hnaive (Fin 367) (Fin 331) (Fin 271)
    obtain ⟨Ur1, Vr1, Wr1, hr1⟩ := hprod ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2))
      (Fin 367) ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) (Fin 331)
      ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) (Fin 271)
      ((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) (Fin 367 × Fin 331 × Fin 271)
      U64 V64 W64 Ua Va Wa h64 ha
    obtain ⟨Ub, Vb, Wb, hb⟩ := hnaive (Fin 331) (Fin 271) (Fin 367)
    obtain ⟨Ur2, Vr2, Wr2, hr2⟩ := hprod ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2))
      (Fin 331) ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) (Fin 271)
      ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) (Fin 367)
      ((Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7)) (Fin 331 × Fin 271 × Fin 367)
      U64 V64 W64 Ub Vb Wb h64 hb
    exact ⟨⟨Ur1, Vr1, Wr1, by norm_num [Fintype.card_prod], hr1⟩,
      ⟨Ur2, Vr2, Wr2, by norm_num [Fintype.card_prod], hr2⟩,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro 𝕜 _ m n p r hm hn hp U V W hident
    have hflat : ∀ (m n p r : ℕ), 0 < n →
        ∀ (U : Fin r → Fin m → Fin n → 𝕜) (V : Fin r → Fin n → Fin p → 𝕜)
          (W : Fin r → Fin m → Fin p → 𝕜),
        (∀ (i i' : Fin m) (j j' : Fin n) (k k' : Fin p),
          (∑ q : Fin r, U q i j * V q j' k * W q i' k') =
            if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → m * p ≤ r := by
      intro m n p r hn U V W hident
      set z : Fin n := ⟨0, hn⟩ with hz
      have hli : LinearIndependent 𝕜
          (fun t : Fin m × Fin p => fun q : Fin r => W q t.1 t.2) := by
        rw [linearIndependent_iff']
        intro s c hsum t ht
        have hpoint : ∀ q : Fin r, (∑ u ∈ s, c u * W q u.1 u.2) = 0 := by
          intro q
          have hq := congrFun hsum q
          simpa [Finset.sum_apply, smul_eq_mul] using hq
        have hpair : (∑ q : Fin r, (U q t.1 z * V q z t.2) *
            (∑ u ∈ s, c u * W q u.1 u.2)) = 0 := by simp [hpoint]
        have hcalc : (∑ q : Fin r, (U q t.1 z * V q z t.2) *
              (∑ u ∈ s, c u * W q u.1 u.2)) = c t := by
          calc (∑ q : Fin r, (U q t.1 z * V q z t.2) *
                (∑ u ∈ s, c u * W q u.1 u.2))
              = ∑ q : Fin r, ∑ u ∈ s, (U q t.1 z * V q z t.2) * (c u * W q u.1 u.2) := by
                apply Finset.sum_congr rfl
                intro q _
                rw [Finset.mul_sum]
            _ = ∑ u ∈ s, ∑ q : Fin r, (U q t.1 z * V q z t.2) * (c u * W q u.1 u.2) :=
                Finset.sum_comm
            _ = ∑ u ∈ s, c u * (∑ q : Fin r, U q t.1 z * V q z t.2 * W q u.1 u.2) := by
                apply Finset.sum_congr rfl
                intro u _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro q _
                ring
            _ = ∑ u ∈ s, c u * (if t.1 = u.1 ∧ z = z ∧ t.2 = u.2 then (1 : 𝕜) else 0) := by
                apply Finset.sum_congr rfl
                intro u _
                rw [hident t.1 u.1 z z t.2 u.2]
            _ = c t * (if t.1 = t.1 ∧ z = z ∧ t.2 = t.2 then (1 : 𝕜) else 0) := by
                apply Finset.sum_eq_single t
                · intro u _ hut
                  have hcond : ¬ (t.1 = u.1 ∧ z = z ∧ t.2 = u.2) := by
                    intro hcond
                    apply hut
                    exact Prod.ext hcond.1.symm hcond.2.2.symm
                  rw [if_neg hcond, mul_zero]
                · intro hmem
                  exact absurd ht hmem
            _ = c t := by simp
        rw [hcalc] at hpair
        exact hpair
      have hle := hli.fintype_card_le_finrank
      simpa [Fintype.card_prod, Module.finrank_fintype_fun_eq_card] using hle
    obtain ⟨U1, V1, W1, h1⟩ := hcyc 𝕜 (Fin m) (Fin n) (Fin p) (Fin r) U V W hident
    obtain ⟨U2', V2', W2', h2'⟩ := hcyc 𝕜 (Fin n) (Fin p) (Fin m) (Fin r) U1 V1 W1 h1
    refine ⟨?_, ?_, hflat m n p r hn U V W hident⟩
    · have h := hflat n p m r hp U1 V1 W1 h1
      rw [mul_comm m n]; exact h
    · have h := hflat p m n r hm U2' V2' W2' h2'
      rw [mul_comm n p]; exact h
  · intro R S T U V W X Y Z Q L M N O P H I J K F G H D E AA AB AC AD AE AF AG AH AI AJ AK AL AM AN AO AP AQ AR AS AT AU AV AW AX AY AZ BA BB BC BD BE BF BG BH BI BJ BK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g h l t u v x y z w d e a c b o s aa bb cc dd ee ff gg hh ii jj kk ll mm nn oo pp qq rr ss tt uu vv ww xx yy zz aaa bbb ccc ddd eee fff ggg hhh iii jjj kkk lll mmm nnn ooo ppp m n p r hdecomp
    obtain ⟨A, B, C, hident⟩ := hdecomp
    obtain ⟨A1, B1, C1, h1⟩ := hcyc R (Fin m) (Fin n) (Fin p) (Fin r) A B C hident
    refine ⟨fun q i j => (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (A1 q i j),
      fun q j k => (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (B1 q j k),
      fun q i k => (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (C1 q i k), ?_⟩
    intro i i' j j' k k'
    have hsum : (∑ q : Fin r, (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (A1 q i j) *
        (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (B1 q j' k) *
        (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (C1 q i' k')) =
        (ppp.comp (ooo.comp (nnn.comp (mmm.comp (lll.comp (kkk.comp (jjj.comp (iii.comp (hhh.comp (ggg.comp (fff.comp (eee.comp (ddd.comp (ccc.comp (bbb.comp (aaa.comp (zz.comp (yy.comp (xx.comp (ww.comp (vv.comp (uu.comp (tt.comp (ss.comp (rr.comp (qq.comp (pp.comp (oo.comp (nn.comp (mm.comp (ll.comp (kk.comp (jj.comp (ii.comp (hh.comp (gg.comp (ff.comp (ee.comp (dd.comp (cc.comp (bb.comp (aa.comp (s.comp (o.comp (b.comp (c.comp (a.comp (e.comp (d.comp (w.comp (z.comp (y.comp (x.comp (v.comp (u.comp (t.comp (l.comp (h.comp (g.comp f)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          (∑ q : Fin r, A1 q i j * B1 q j' k * C1 q i' k') := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp [map_mul]
    rw [hsum, h1 i i' j j' k k']
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk]
