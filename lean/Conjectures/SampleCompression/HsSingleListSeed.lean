import Mathlib

theorem Conjectures.SampleCompression.HsSingleListSeed : (by
  classical
  let one (Y : Type) (H : Set (Y → Bool)) (B : Finset Y) : Prop :=
    (∃! t : Y → Bool, t ∈ H ∧ ∀ y ∈ B, t y = false) ∧
    (∀ u ∈ H, ∀ y ∈ B, ∀ z ∈ B, u y = true → u z = true → y = z)
  let owns (Y : Type) (B : Finset Y) (y : Y) (u : Y → Bool) : Prop :=
    u y = true ∧ ∀ z ∈ B, z ≠ y → u z = false
  let dataOK (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) : Prop :=
    (∀ B ∈ Bs, B.card = (4^k-1)/3 ∧ one Y H B ∧
      ∃ F ⊆ B, k ≤ F.card ∧ ∀ y ∈ F, ∃ u ∈ H, owns Y B y u) ∧
    (∀ u ∈ H, ∃ B ∈ Bs, ∀ y ∈ B, u y = false) ∧
    (∃ slot : Y → Fin (4^k), ∀ B ∈ Bs, Set.InjOn slot ↑B) ∧
    (∃ (mark : Set Y) (backup : Finset (Y → Bool)) (V : Y → Finset (Y → Bool)),
      backup.card ≤ 2 ∧ (∀ u ∈ backup, u ∈ H) ∧
      (∀ x, (V x).card ≤ k^3 ∧ ∀ u ∈ V x, u ∈ H) ∧
      ∀ B ∈ Bs, ∃ x ∈ B, x ∈ mark ∧ (∀ y ∈ B, y ∈ mark → y = x) ∧
        (∃ u ∈ backup, owns Y B x u) ∧
        ∃ D ⊆ B, k^3 ≤ D.card ∧ ∀ y ∈ D, ∃ u ∈ V x, owns Y B y u)
  let groups (Y : Type) (Bs : Finset (Finset Y)) (k : ℕ) :=
    {A : Finset Y // A.Nonempty ∧ A.card ≤ k ∧ ∃ B ∈ Bs, A ⊆ B}
  let lift (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k : ℕ) :
      Set (groups Y Bs k → Bool) :=
    {g | ∃ u ∈ H, ∀ A, g A = true ↔ ∃ y ∈ A.val, u y = true}
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∃ d₀ : ℕ, ∀ d ≥ d₀,
    let k : ℕ := 2^(d/50)
    ∀ (Y : Type) (_ : Fintype Y) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)),
      dataOK Y H Bs k →
      let X := groups Y Bs k
      let G := lift Y H Bs k
      vc X G d →
      ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S : Finset (X × Bool), real X G S → (∃ B ∈ Bs, ∀ p ∈ S, p.1.val ⊆ B) →
        ∃ K ⊆ S, K.card ≤ d ∧ ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) := by
  set_option maxHeartbeats 8000000 in
    classical
    have bounds : ∃ d₀ : ℕ, ∀ d ≥ d₀, let k : ℕ := 2^(d/50); let N := k^3+2; 2 ≤ d ∧ 4 * d * k ≤ k^3 ∧ 4 * k ≤ k^3 ∧ ((4^k+1)^k)^(d-1) * N * (N-1)^(2^(d-1)) < N^(2^(d-1)) := by
      have bern (x n : ℕ) : x^(n+1) + (n+1)*x^n ≤ (x+1)^(n+1) := by
        induction n with
        | zero => simp
        | succ n ih =>
          calc
            _ ≤ (x^(n+1) + (n+1)*x^n) * (x+1) := by
              rw [pow_succ x (n+1), pow_succ x n]
              nlinarith [Nat.zero_le ((n+1)*x^n)]
            _ ≤ (x+1)^(n+1) * (x+1) := Nat.mul_le_mul_right _ ih
            _ = _ := (pow_succ _ _).symm
      refine ⟨450, ?_⟩
      intro d hd
      let m := d/50
      let k : ℕ := 2^m
      let N := k^3+2
      have hm : 9 ≤ m := by unfold m; omega
      have hk : 512 ≤ k := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hm
      have hsmall (t : ℕ) : t < 2 ^ t := by
        induction t with
        | zero => decide
        | succ t ih => rw [pow_succ]; omega
      have hmk : m < k := hsmall m
      have hdk : d ≤ 100*k := by
        have : d < 50*(m+1) := by unfold m; omega
        omega
      have h4 : 4*d ≤ k*k := by nlinarith
      have hdk3 : 4*d*k ≤ k^3 := by
        exact (Nat.mul_le_mul_right k h4).trans_eq (by ring)
      refine ⟨by omega, hdk3, le_trans (Nat.mul_le_mul_right k (show 4 ≤ 4*d by omega)) hdk3, ?_⟩
      change ((4^k+1)^k)^(d-1)*N*(N-1)^(2^(d-1)) < N^(2^(d-1))
      have hkc : k ≤ k^3 := by
        simpa using (pow_le_pow_right₀ (show 1 ≤ k by omega) (show 1 ≤ (3:ℕ) by decide))
      have hN : N ≤ 2*k^3 := by unfold N; omega
      have hp : 4^k+1 ≤ 2^(3*k) := by
        calc
          _ ≤ 2*4^k := by
            have : 0 < (4:ℕ)^k := by positivity
            omega
          _ = 2^(1+2*k) := by rw [pow_add, pow_mul] <;> norm_num
          _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
      let B := 3*k*k*(d-1)+(1+m*3)+1
      have hb : B ≤ 305*k^3 := by
        have h1 : 3*k*k*(d-1) ≤ 300*k^3 :=
          (Nat.mul_le_mul_left (3*k*k) (show d-1 ≤ 100*k by omega)).trans_eq (by ring)
        unfold B
        omega
      have hBN : N*B ≤ 2^(d-1) := by
        calc
          _ ≤ 2*k^3*(305*k^3) := Nat.mul_le_mul hN hb
          _ = 610*k^6 := by ring
          _ ≤ 1024*k^6 := Nat.mul_le_mul_right _ (by decide)
          _ = 2^(10+m*6) := by rw [pow_add, pow_mul 2 m 6] <;> rfl
          _ ≤ _ := pow_le_pow_right₀ (by decide) (by unfold m; omega)
      have ha : ((4^k+1)^k)^(d-1)*N < 2^B := by
        calc
          _ ≤ ((2^(3*k))^k)^(d-1)*(2*k^3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _) hN
          _ = 2^(3*k*k*(d-1)+(1+m*3)) := by
            rw [pow_add, pow_mul 2 (3*k*k) (d-1), pow_mul 2 (3*k) k, pow_add 2 1 (m*3),
              pow_one, pow_mul 2 m 3]
          _ < _ := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
      have hn : 2 ≤ N := by unfold N; omega
      have hbl : 2*(N-1)^N ≤ N^N := by
        have h := bern (N-1) (N-1)
        rw [Nat.sub_add_cancel (show 1 ≤ N by omega)] at h
        have hl : (N-1)^N ≤ N*(N-1)^(N-1) := by
          calc
            _ = (N-1)*(N-1)^(N-1) := by rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ N by omega)]
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        omega
      let R := 2^(d-1)-N*B
      have hr : N*B+R = 2^(d-1) := Nat.add_sub_of_le hBN
      calc
        _ < 2^B*(N-1)^(2^(d-1)) := Nat.mul_lt_mul_of_pos_right ha (pow_pos (show 0 < N-1 by omega) _)
        _ = (2*(N-1)^N)^B*(N-1)^R := by rw [← hr, pow_add (N-1) (N*B) R, pow_mul (N-1) N B, mul_pow 2 ((N-1)^N) B, mul_assoc]
        _ ≤ (N^N)^B*N^R := Nat.mul_le_mul (Nat.pow_le_pow_left hbl _) (Nat.pow_le_pow_left (by omega) _)
        _ = N^(2^(d-1)) := by rw [← pow_mul, ← pow_add, hr]
    have color (T : Type) [Fintype T] (N m : ℕ) (hN : 0 < N)
        (hm : Fintype.card T ^ m * N * (N-1)^(2^m) < N^(2^m)) :
        ∃ c : Finset T → Fin N, ∀ D : Finset T, D.card = m → ∀ i, ∃ U ⊆ D, c U = i := by
      classical
      let J := ((Finset.univ : Finset T).powersetCard m) ×ˢ (Finset.univ : Finset (Fin N))
      let s (p : Finset T × Fin N) (U : Finset T) : Finset (Fin N) :=
        if U ∈ p.1.powerset then Finset.univ.erase p.2 else Finset.univ
      let bad (p : Finset T × Fin N) : Finset (Finset T → Fin N) := Fintype.piFinset (s p)
      let q := Fintype.card (Finset T)
      have hcnt (p : Finset T × Fin N) (hp : p ∈ J) :
          (bad p).card * N^(2^m) = N^q * (N-1)^(2^m) := by
        have hd : p.1.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        have hc : p.1.powerset.card = 2^m := by rw [Finset.card_powerset, hd]
        let R := (Finset.univ : Finset (Finset T)) \ p.1.powerset
        have hq : R.card + 2^m = q := by
          rw [← hc]
          exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
        have hR : (∏ U ∈ R, (s p U).card) = N ^ R.card := by
          calc
            _ = ∏ _U ∈ R, N := Finset.prod_congr rfl (fun U hU => by
              simp only [s, if_neg (Finset.mem_sdiff.mp hU).2, Finset.card_univ, Fintype.card_fin])
            _ = _ := Finset.prod_const _
        have hD : (∏ U ∈ p.1.powerset, (s p U).card) = (N-1)^(2^m) := by
          calc
            _ = ∏ _U ∈ p.1.powerset, (N-1) := Finset.prod_congr rfl (fun U hU => by
              simp only [s, if_pos hU, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
            _ = _ := by rw [Finset.prod_const, hc]
        unfold bad
        rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ p.1.powerset), hR, hD,
          ← hq, pow_add, mul_right_comm]
      have hJ : J.card ≤ Fintype.card T ^ m * N := by
        unfold J
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
      by_contra! h
      have hall : (Finset.univ : Finset (Finset T → Fin N)) ⊆ J.biUnion bad := by
        intro c _
        obtain ⟨D, hd, i, hi⟩ := h c
        refine Finset.mem_biUnion.mpr ⟨(D,i), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hd⟩, Finset.mem_univ _⟩, ?_⟩
        apply Fintype.mem_piFinset.mpr
        intro U
        change c U ∈ (if U ∈ D.powerset then Finset.univ.erase i else Finset.univ)
        split_ifs with hu
        · exact Finset.mem_erase.mpr ⟨hi U (Finset.mem_powerset.mp hu), Finset.mem_univ _⟩
        · exact Finset.mem_univ _
      have hh := (Finset.card_le_card hall).trans Finset.card_biUnion_le
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hh
      have hb : N^q * N^(2^m) ≤ N^q * (Fintype.card T ^ m * N * (N-1)^(2^m)) := by
        calc
          _ ≤ (∑ p ∈ J, (bad p).card) * N^(2^m) := Nat.mul_le_mul_right _ hh
          _ = ∑ _p ∈ J, N^q * (N-1)^(2^m) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl hcnt
          _ = J.card * (N^q * (N-1)^(2^m)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Fintype.card T ^ m * N) * (N^q * (N-1)^(2^m)) := Nat.mul_le_mul_right _ hJ
          _ = _ := by ring
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hm (pow_pos hN q))) hb
    
    have encode (Y : Type) (k : ℕ) (slot : Y → Fin (4^k)) :
        ∃ e : Finset Y → (Fin k → Option (Fin (4^k))),
        ∀ B : Finset Y, Set.InjOn slot ↑B → ∀ U V : Finset Y, U ⊆ B → V ⊆ B →
        U.card ≤ k → V.card ≤ k → e U = e V → U = V := by
      classical
      have aux : ∀ U : Finset Y, ∃ w : Fin k → Option (Fin (4^k)),
          U.card ≤ k → ∀ z, z ∈ U.image slot ↔ ∃ i, w i = some z := by
        intro U
        by_cases hU : U.card ≤ k
        · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
            (α := ↥U) (β := Fin k) (by simpa using hU)
          refine ⟨fun i => if h : ∃ x : ↥U, f x = i then some (slot h.choose.val) else none, ?_⟩
          intro _ z
          constructor
          · intro hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            let a : ↥U := ⟨x, hx⟩
            refine ⟨f a, ?_⟩
            have ha : ∃ y : ↥U, f y = f a := ⟨a, rfl⟩
            dsimp only
            rw [dif_pos ha, f.injective ha.choose_spec]
          · rintro ⟨i, hi⟩
            dsimp only at hi
            by_cases hh : ∃ x : ↥U, f x = i
            · rw [dif_pos hh] at hi
              exact Finset.mem_image.mpr ⟨hh.choose.val, hh.choose.property, Option.some.inj hi⟩
            · rw [dif_neg hh] at hi
              contradiction
        · exact ⟨fun _ => none, fun h => (hU h).elim⟩
      choose e he using aux
      refine ⟨e, ?_⟩
      intro B hB U V hUB hVB hu hv huv
      apply (Finset.image_eq_image_iff_of_injOn hB hUB hVB).mp
      ext z
      rw [he U hu z, he V hv z, huv]
    
    have vote (A I : Type) (K : Finset A) (D : Finset I) (hD : 0 < D.card)
        (f : I → Finset A) (hf : ∀ i ∈ D, f i ⊆ K) (S : Finset A)
        (ok : Finset A → A → Prop) [∀ u p, Decidable (ok u p)]
        (h : ∀ p ∈ S, 4 * (D.filter (fun i => ¬ ok (f i) p)).card ≤ D.card) :
        ∃ w : Finset A → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if ok U p then w U else 0 := by
      classical
      have hd : (0 : ℝ) < D.card := by exact_mod_cast hD
      let w : Finset A → ℝ := fun U =>
        ∑ i ∈ D, if f i = U then 1 / (D.card : ℝ) else 0
      have exchange (g : Finset A → ℝ) :
          (∑ U ∈ K.powerset, g U * w U) = ∑ i ∈ D, g (f i) / (D.card : ℝ) := by
        simp only [w, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hmem : f i ∈ K.powerset := Finset.mem_powerset.mpr (hf i hi)
        rw [Finset.sum_ite_eq, if_pos hmem, ← mul_div_assoc, mul_one]
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · intro U _
        exact Finset.sum_nonneg (fun i _ => by split <;> positivity)
      · have e := exchange (fun _ => 1)
        simpa [Finset.sum_const, nsmul_eq_mul, hd.ne'] using e
      · intro p hp
        have he : (∑ U ∈ K.powerset, if ok U p then w U else 0) =
            ((D.filter (fun i => ok (f i) p)).card : ℝ) / (D.card : ℝ) := by
          have e := exchange (fun U => if ok U p then 1 else 0)
          simp only [ite_mul, one_mul, zero_mul, ite_div, zero_div] at e
          rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        rw [he]
        have hc := D.card_filter_add_card_filter_not (fun i => ok (f i) p)
        have hb := h p hp
        have hn : 3 * D.card ≤ 4 * (D.filter (fun i => ok (f i) p)).card := by omega
        apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) hd).mpr
        rw [mul_comm _ (4:ℝ)]
        exact_mod_cast hn
    have voter (Y A : Type) (s : A → Finset Y) (K : Finset A) (D : Finset Y) (k d : ℕ)
        (hd : K.card ≤ d) (hk : ∀ a, (s a).card ≤ k) (hb : 4*d*k ≤ k^3)
        (hd2 : 2 ≤ d) (hkp : 0 < k) (hD : k^3 ≤ D.card) :
        ∃ E ⊆ D, 4*k ≤ E.card ∧ ∀ y ∈ E, ∀ p ∈ K, y ∉ s p := by
      classical
      have hbad : (K.biUnion s).card ≤ d * k := calc
        (K.biUnion s).card ≤ ∑ a ∈ K, (s a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ K, k := Finset.sum_le_sum fun a _ => hk a
        _ = K.card * k := by simp
        _ ≤ d * k := Nat.mul_le_mul_right k hd
      refine ⟨D \ K.biUnion s, Finset.sdiff_subset, ?_, ?_⟩
      · have hsub := Finset.le_card_sdiff (K.biUnion s) D
        have hmul := Nat.mul_le_mul_right k hd2
        rw [Nat.mul_assoc] at hb
        omega
      · intro y hy p hp hys
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨p, hp, hys⟩)
    have enum (A : Type) [Nonempty A] (D : Finset A) (N : ℕ) (h : D.card ≤ N) :
        ∃ e : Fin N → A, ∀ x ∈ D, ∃ i, e i = x := by
      classical
      refine ⟨fun i => if hi : i.val < D.card then
        (D.equivFin.symm ⟨i.val, hi⟩).val else Classical.choice (inferInstance : Nonempty A), ?_⟩
      intro x hx
      let j := D.equivFin ⟨x, hx⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, ?_⟩
      dsimp only
      rw [dif_pos j.isLt]
      exact congrArg Subtype.val (D.equivFin.symm_apply_apply ⟨x,hx⟩)
    
    have code (A T : Type) [LinearOrder A] (N m : ℕ) (c : Finset T → Fin N)
        (hc : ∀ D : Finset T, D.card = m → ∀ i, ∃ U ⊆ D, c U = i)
        (enc : A → T) (P : A → Prop) [DecidablePred P] :
        ∃ choose : Finset A → Option (A × Fin N),
          ∀ (K : Finset A) (a : A), K.card = m+1 → Set.InjOn enc ↑K → a ∈ K → P a →
            (∀ b ∈ K, P b → a ≤ b) → ∀ i, ∃ U ⊆ K, a ∈ U ∧ choose U = some (a,i) := by
      classical
      let pick : Finset A → Option (A × Fin N) := fun U =>
        if h : (U.filter P).Nonempty then
          some ((U.filter P).min' h, c ((U.erase ((U.filter P).min' h)).image enc))
        else none
      refine ⟨pick, ?_⟩
      intro K a hK hinj ha hPa hleast i
      have hinj' : Set.InjOn enc ↑(K.erase a) := by
        intro x hx y hy hxy
        exact hinj (Finset.erase_subset a K hx) (Finset.erase_subset a K hy) hxy
      have hcard : ((K.erase a).image enc).card = m := by
        rw [Finset.card_image_iff.mpr hinj', Finset.card_erase_of_mem ha, hK, Nat.add_sub_cancel]
      obtain ⟨D, hD, hcol⟩ := hc _ hcard i
      let V := (K.erase a).filter (fun x => enc x ∈ D)
      have hV : V ⊆ K.erase a := Finset.filter_subset _ _
      have hnot : a ∉ V := fun h => (Finset.mem_erase.mp (hV h)).1 rfl
      have him : V.image enc = D := by
        ext t
        constructor
        · intro ht
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          exact (Finset.mem_filter.mp hx).2
        · intro ht
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hD ht)
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ht⟩, rfl⟩
      have hs : insert a V ⊆ K :=
        Finset.insert_subset ha (by intro x hx; exact Finset.erase_subset a K (hV hx))
      have ham : a ∈ (insert a V).filter P :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hPa⟩
      have hn : ((insert a V).filter P).Nonempty := ⟨a, ham⟩
      have hmin : ((insert a V).filter P).min' hn = a := by
        refine le_antisymm (Finset.min'_le _ _ ham) ?_
        obtain ⟨hb, hPb⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hn)
        exact hleast _ (hs hb) hPb
      refine ⟨insert a V, hs, Finset.mem_insert_self _ _, ?_⟩
      dsimp only [pick]
      rw [dif_pos hn, hmin, Finset.erase_insert hnot, him, hcol]
    
    
    intro one owns dataOK groups lift vc real fits star consistent
    obtain ⟨d₀, hbound⟩ := bounds
    refine ⟨d₀, ?_⟩
    intro d hd k Y _ H Bs hdata X G _
    obtain ⟨hd2, hb, _, hnum⟩ := hbound d hd
    obtain ⟨hB, _, ⟨slot, hs⟩, mark, backup, V, hback, hbackH, hV, hmark⟩ := hdata
    have hkp : 0 < k := pow_pos (by decide : 0 < 2) _
    let N := k^3+2
    let T := Fin k → Option (Fin (4^k))
    have hcT : Fintype.card T = (4^k+1)^k := by simp [T, Fintype.card_fun]
    obtain ⟨c, hc⟩ := color T N (d-1) (by unfold N; omega) (by rw [hcT]; exact hnum)
    obtain ⟨e, he⟩ := encode Y k slot
    let A := X × Bool
    letI : Fintype X := Fintype.ofFinite X
    letI : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
    let s (p : A) := p.1.val
    have hsk (p : A) : (s p).card ≤ k := p.1.property.2.1
    let enc (p : A) : T := e (s p)
    let pos (p : A) := p.2 = true
    let mk (p : A) := ∃ x ∈ s p, x ∈ mark
    let anyP (_ : A) := True
    obtain ⟨cp,hcp⟩ := code A T N (d-1) c hc enc pos
    obtain ⟨cm,hcm⟩ := code A T N (d-1) c hc enc mk
    obtain ⟨ca,hca⟩ := code A T N (d-1) c hc enc anyP
    let hyp (u : Y → Bool) (a : X) := decide (∃ y ∈ a.val, u y = true)
    have hhyp (u : Y → Bool) (hu : u ∈ H) : hyp u ∈ G := by
      exact ⟨u,hu,fun a => by simp only [hyp, decide_eq_true_eq]⟩
    let z : Y → Bool := fun _ => false
    let owner (y : Y) := if h : ∃ u ∈ H, u y = true then h.choose else z
    let mx (p : A) : Option Y := if h : mk p then some h.choose else none
    let M (p : A) := (mx p).elim (∅ : Finset (Y → Bool)) V
    have hM (p : A) : (M p).card ≤ N := by
      unfold M mx
      split_ifs with h
      · exact (hV h.choose).1.trans (Nat.le_add_right _ _)
      · simp
    have hsN (p : A) : (s p).card ≤ N := by
      exact (hsk p).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) k).trans (Nat.le_add_right _ _))
    obtain ⟨ep,hep⟩ := Classical.axiomOfChoice (fun p => enum (Y → Bool) ((s p).image owner) N
      (Finset.card_image_le.trans (hsN p)))
    obtain ⟨em,hem⟩ := Classical.axiomOfChoice (fun p => enum (Y → Bool) (M p) N (hM p))
    obtain ⟨ea,hea⟩ := enum (Y → Bool) backup N (hback.trans (Nat.le_add_left _ _))
    let cand (U : Finset A) : X → Bool :=
      if ∃ p ∈ U, pos p then hyp ((cp U).elim z (fun r => ep r.1 r.2))
      else if ∃ p ∈ U, mk p then hyp ((cm U).elim z (fun r => em r.1 r.2))
      else hyp ((ca U).elim z (fun r => ea r.2))
    let L (U : Finset A) :=
      if cand U ∈ G ∧ fits (cand U) U then cand U
      else if h : real X G U then h.choose else cand U
    have hl (U : Finset A) (hU : real X G U) : L U ∈ G ∧ fits (L U) U := by
      unfold L
      split_ifs with h
      · exact h
      · exact hU.choose_spec
    have huse (U : Finset A) (u : Y → Bool) (hu : u ∈ H) (eq : cand U = hyp u)
        (fit : ∀ p ∈ U, hyp u p.1 = p.2) : L U = hyp u := by
      have h : cand U ∈ G ∧ fits (cand U) U := by
        rw [eq]
        exact ⟨hhyp _ hu,fun x b hx => fit (x,b) hx⟩
      exact (if_pos h : L U = cand U).trans eq
    refine ⟨L, hl, ?_⟩
    intro S hS hsub
    obtain ⟨B,hBs,hSB⟩ := hsub
    obtain ⟨g,hg,fg⟩ := hS
    obtain ⟨u,hu,ug⟩ := hg
    have hlabel (p : A) (hp : p ∈ S) : g p.1 = p.2 := fg p.1 p.2 hp
    have inj : Set.InjOn enc ↑S := by
      intro p hp q hq heq
      have h1 : p.1 = q.1 := Subtype.ext (he B (hs B hBs) _ _ (hSB p hp) (hSB q hq) (hsk p) (hsk q) heq)
      exact Prod.ext h1 (by rw [← hlabel p hp, ← hlabel q hq, h1])
    let ok (U : Finset A) (p : A) := L U p.1 = p.2
    have single (U : Finset A) (hU : U ⊆ S) (hu' : U.card ≤ d) (hfit : ∀ p ∈ S, ok U p) :
        ∃ K ⊆ S, K.card ≤ d ∧ ∃ w : Finset A → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0 := by
      refine ⟨U,hU,hu',vote A Unit U {()} (by simp) (fun _ => U) (fun _ _ => Finset.Subset.refl _) S
        (fun U p => L U p.1 = p.2) ?_⟩
      intro p hp
      have hh : L U p.1 = p.2 := hfit p hp
      simp [hh]
    by_cases small : S.card ≤ d
    · have rS : real X G S := ⟨g,⟨u,hu,ug⟩,fg⟩
      exact single S (Finset.Subset.refl _) small (fun p hp => (hl S rS).2 _ _ hp)
    have chooseK (P : A → Prop) [DecidablePred P] (h : ∃ p ∈ S, P p) :
        ∃ a ∈ S, P a ∧ ∃ K ⊆ S, a ∈ K ∧ K.card = d ∧ (∀ b ∈ K, P b → @LE.le A (inferInstance : LinearOrder A).toLE a b) := by
      have hn : (S.filter P).Nonempty := Finset.filter_nonempty_iff.mpr h
      let a := (S.filter P).min' hn
      obtain ⟨ha,haP⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hn)
      obtain ⟨K,haK,hK,hcard⟩ := Finset.exists_subsuperset_card_eq
        (Finset.singleton_subset_iff.mpr ha) (show ({a} : Finset A).card ≤ d by rw [Finset.card_singleton]; omega)
        (le_of_not_ge small)
      exact ⟨a,ha,haP,K,hK,Finset.singleton_subset_iff.mp haK,hcard,
        fun b hb' hp => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hK hb',hp⟩)⟩
    have hdd : d = d-1+1 := by omega
    have huniq := (hB B hBs).2.1.2
    have hv (v : Y → Bool) (hvH : v ∈ H) (y : Y) (hy : y ∈ B) (hvy : v y = true)
        (p : A) (hp : p ∈ S) : hyp v p.1 = true ↔ y ∈ s p := by
      unfold hyp
      rw [decide_eq_true_eq]
      exact ⟨fun ⟨x,hx,hvx⟩ => (huniq v hvH x (hSB p hp hx) y hy hvx hvy) ▸ hx, fun h => ⟨y,h,hvy⟩⟩
    by_cases hp : ∃ p ∈ S, pos p
    · obtain ⟨a,ha,hpa,K,hK,haK,hcard,hmin⟩ := chooseK pos hp
      obtain ⟨y,hy,hyu⟩ := (ug a.1).mp ((hlabel a ha).trans hpa)
      have hyB := hSB a ha hy
      have hey : ∃ v ∈ H, v y = true := ⟨u,hu,hyu⟩
      have ho : owner y ∈ H ∧ owner y y = true := by
        unfold owner
        rw [dif_pos hey]
        exact hey.choose_spec
      obtain ⟨i,hi⟩ := hep a (owner y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
      obtain ⟨U,hU,haU,hcU⟩ := hcp K a (hcard.trans hdd) (inj.mono hK) haK hpa hmin i
      have eq : cand U = hyp (owner y) := by
        unfold cand
        rw [if_pos (show ∃ p ∈ U, pos p from ⟨a,haU,hpa⟩),hcU]
        exact congrArg hyp hi
      have hf (p : A) (h : p ∈ S) : hyp (owner y) p.1 = p.2 := by
        apply Bool.eq_iff_iff.mpr
        rw [hv _ ho.1 _ hyB ho.2 p h, ← hlabel p h, ug]
        exact ⟨fun hz => ⟨y,hz,hyu⟩,fun ⟨x,hx,hxu⟩ =>
          (huniq u hu x (hSB p h hx) y hyB hxu hyu) ▸ hx⟩
      have hlU := huse U _ ho.1 eq (fun p h => hf p (hK (hU h)))
      exact single U (hU.trans hK) ((Finset.card_le_card hU).trans hcard.le)
        (fun p h => by unfold ok; rw [hlU]; exact hf p h)
    have neg (p : A) (h : p ∈ S) : p.2 = false :=
      Bool.eq_false_iff.mpr (fun h' => hp ⟨p,h,h'⟩)
    have np (U : Finset A) (hU : U ⊆ S) : ¬ ∃ p ∈ U, pos p :=
      fun ⟨p,h,hp'⟩ => hp ⟨p,hU h,hp'⟩
    obtain ⟨x,hx,hxm,hmx,⟨b,hb',hbo⟩,D,hD,hdD,hown⟩ := hmark B hBs
    by_cases hm : ∃ p ∈ S, mk p
    · obtain ⟨a,ha,hma,K,hK,haK,hcard,hmin⟩ := chooseK mk hm
      have hma' : M a = V x := by
        have heq := hmx hma.choose (hSB a ha hma.choose_spec.1) hma.choose_spec.2
        unfold M mx
        rw [dif_pos hma,heq]
        rfl
      obtain ⟨E,hE,hle,hskip⟩ := voter Y A s K D k d hcard.le hsk hb hd2 hkp hdD
      have get (y : Y) (hy : y ∈ E) :
          ∃ U ⊆ K, ∀ p ∈ S, ¬ ok U p → y ∈ s p := by
        obtain ⟨v,hv',ho⟩ := hown y (hE hy)
        have hvH := (hV x).2 v hv'
        have hvy := hv v hvH y (hD (hE hy)) ho.1
        obtain ⟨i,hi⟩ := hem a v (by rw [hma']; exact hv')
        obtain ⟨U,hU,haU,hcU⟩ := hcm K a (hcard.trans hdd) (inj.mono hK) haK hma hmin i
        have eq : cand U = hyp v := by
          unfold cand
          rw [if_neg (np U (hU.trans hK)),if_pos (show ∃ p ∈ U, mk p from ⟨a,haU,hma⟩),hcU]
          exact congrArg hyp hi
        have hlU := huse U _ hvH eq (by
          intro p h
          rw [neg p (hK (hU h)),Bool.eq_false_iff,Ne,hvy p (hK (hU h))]
          exact hskip y hy p (hU h))
        refine ⟨U,hU,?_⟩
        intro p h hn
        apply (hvy p h).mp
        unfold ok at hn
        rw [hlU,neg p h] at hn
        exact Bool.eq_true_of_not_eq_false hn
      let f (y : Y) := if h : y ∈ E then (get y h).choose else ∅
      have hf (y : Y) (hy : y ∈ E) : f y ⊆ K ∧ ∀ p ∈ S, ¬ ok (f y) p → y ∈ s p := by
        unfold f
        rw [dif_pos hy]
        exact (get y hy).choose_spec
      refine ⟨K,hK,hcard.le,vote A Y K E (by omega) f (fun y hy => (hf y hy).1) S
        (fun U p => L U p.1 = p.2) ?_⟩
      intro p h
      apply le_trans _ hle
      apply Nat.mul_le_mul_left
      apply le_trans _ (hsk p)
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hy',hn⟩ := Finset.mem_filter.mp hy
      exact (hf y hy').2 p h hn
    · have hnS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a,ha,hta,K,hK,haK,hcard,hmin⟩ := chooseK anyP
        ⟨hnS.choose,hnS.choose_spec,True.intro⟩
      obtain ⟨i,hi⟩ := hea b hb'
      obtain ⟨U,hU,haU,hcU⟩ := hca K a (hcard.trans hdd) (inj.mono hK) haK hta hmin i
      have eq : cand U = hyp b := by
        have hno : ¬ ∃ p ∈ U, mk p := fun ⟨p,h,t⟩ => hm ⟨p,hK (hU h),t⟩
        unfold cand
        rw [if_neg (np U (hU.trans hK)),if_neg hno,hcU]
        exact congrArg hyp hi
      have hf (p : A) (h : p ∈ S) : hyp b p.1 = p.2 := by
        rw [neg p h,Bool.eq_false_iff,Ne,hv b (hbackH b hb') x hx hbo.1 p h]
        exact fun he' => hm ⟨p,h,x,he',hxm⟩
      have hlU := huse U _ (hbackH b hb') eq (fun p h => hf p (hK (hU h)))
      exact single U (hU.trans hK) ((Finset.card_le_card hU).trans hcard.le)
        (fun p h => by unfold ok; rw [hlU]; exact hf p h)
