import Mathlib

theorem m14RankCertifiedFid : ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), ((-(((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) ^ 2 * ((a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) - 8 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) ^ 3 - 27 * (((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) ^ 2 + 9 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2)) : ℚ) =
    ((a.1.den : ℚ) ^ 6 * (a.2.1.den : ℚ) ^ 3 * (a.2.2.1.den : ℚ) ^ 4
      * (a.2.2.2.1.den : ℚ) ^ 3 * (a.2.2.2.2.den : ℚ) ^ 2)
      * (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).Δ := by
  intro a
  set Lfac : ℚ := ((a.1.den : ℚ) ^ 6 * (a.2.1.den : ℚ) ^ 3 * (a.2.2.1.den : ℚ) ^ 4
      * (a.2.2.2.1.den : ℚ) ^ 3 * (a.2.2.2.2.den : ℚ) ^ 2) with hLfac
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  conv_rhs => rw [← Rat.num_div_den a.1, ← Rat.num_div_den a.2.1,
    ← Rat.num_div_den a.2.2.1, ← Rat.num_div_den a.2.2.2.1,
    ← Rat.num_div_den a.2.2.2.2]
  rw [hLfac]
  push_cast
  field_simp

theorem m14Encoding : Computable (fun q : ℚ => q.num) ∧
    Computable (fun q : ℚ => q.den) ∧
    (∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Primrec f → Primrec g → Primrec (fun z => f z + g z)) ∧
    (∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Primrec f → Primrec g → Primrec (fun z => f z - g z)) ∧
    (∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Primrec f → Primrec g → Primrec (fun z => f z * g z)) ∧
    (∀ {α : Type} [Primcodable α] {f g : α → ℕ},
      Primrec f → Primrec g → Primrec (fun z => (f z : ℤ) - (g z : ℤ))) := by
  have poscomp : Primrec (fun z : ℤ => z.toNat) := by
    have u : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 0) :=
      Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)
    apply (u.comp (α := ℤ) Primrec.encode).of_eq
    intro z
    cases z with
    | ofNat n => change (if 2*n % 2 = 0 then 2*n/2 else 0) = n; split <;> omega
    | negSucc n => change (if (2*n+1) % 2 = 0 then (2*n+1)/2 else 0) = 0; split <;> omega
  have negcomp : Primrec (fun z : ℤ => (-z).toNat) := by
    have u : Primrec (fun n : ℕ => if n % 2 = 0 then 0 else n/2+1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)) (Primrec.const 0)
        (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
    apply (u.comp (α := ℤ) Primrec.encode).of_eq
    intro z
    cases z with
    | ofNat n => change (if 2*n % 2 = 0 then 0 else 2*n/2+1) = (-(n:ℤ)).toNat; split <;> omega
    | negSucc n => change (if (2*n+1) % 2 = 0 then 0 else (2*n+1)/2+1) = n+1; split <;> omega
  have diffcomp : ∀ {α : Type} [Primcodable α] {f g : α → ℕ},
      Primrec f → Primrec g → Primrec (fun z => (f z : ℤ) - (g z : ℤ)) := by
    intro α _ f g hf hg
    apply Primrec.encode_iff.mp
    apply (Primrec.ite (Primrec.nat_le.comp hg hf)
      (Primrec.nat_double.comp (Primrec.nat_sub.comp hf hg))
      (Primrec.nat_double_succ.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))).of_eq
    intro z
    split
    · rw [show (f z : ℤ) - (g z : ℤ) = ((f z - g z : ℕ) : ℤ) by omega]
      rfl
    · rw [show (f z : ℤ) - (g z : ℤ) = Int.negSucc (g z - f z - 1) by omega]
      rfl
  have addcomp : ∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Primrec f → Primrec g → Primrec (fun z => f z + g z) := by
    intro α _ f g hf hg
    apply (diffcomp (Primrec.nat_add.comp (poscomp.comp hf) (poscomp.comp hg))
      (Primrec.nat_add.comp (negcomp.comp hf) (negcomp.comp hg))).of_eq
    intro z
    omega
  have subcomp : ∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Primrec f → Primrec g → Primrec (fun z => f z - g z) := by
    intro α _ f g hf hg
    apply (diffcomp (Primrec.nat_add.comp (poscomp.comp hf) (negcomp.comp hg))
      (Primrec.nat_add.comp (negcomp.comp hf) (poscomp.comp hg))).of_eq
    intro z
    omega
  have mulcomp : ∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Primrec f → Primrec g → Primrec (fun z => f z * g z) := by
    intro α _ f g hf hg
    have a1 := poscomp.comp hf
    have b1 := negcomp.comp hf
    have c1 := poscomp.comp hg
    have d1 := negcomp.comp hg
    apply (diffcomp (Primrec.nat_add.comp (Primrec.nat_mul.comp a1 c1)
        (Primrec.nat_mul.comp b1 d1))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp a1 d1)
        (Primrec.nat_mul.comp b1 c1))).of_eq
    intro z
    have H (x : ℤ) : (x.toNat : ℤ) - (-x).toNat = x := by omega
    push_cast
    calc
      _ = ((f z).toNat - ((-f z).toNat : ℤ)) * ((g z).toNat - ((-g z).toNat : ℤ)) := by ring
      _ = _ := by rw [H, H]
  have powcomp : ∀ {α : Type} [Primcodable α] {f : α → ℤ},
      Primrec f → ∀ k : ℕ, Primrec (fun z => f z ^ k) := by
    intro α _ f hf k
    induction k with
    | zero => simpa using (Primrec.const (α := α) (1 : ℤ))
    | succ k ih => simpa only [pow_succ] using mulcomp ih hf
  have hbddExists : ∀ {α : Type} [Primcodable α] {P : α → ℕ → Prop}
      [∀ a n, Decidable (P a n)] {bound : α → ℕ},
      PrimrecPred (fun an : α × ℕ => P an.1 an.2) → Primrec bound →
      PrimrecPred (fun a => ∃ n ≤ bound a, P a n) := by
    intro α _ P _ bound hP hb
    obtain ⟨hPdec, hP'⟩ := hP
    refine ⟨fun a => Classical.propDecidable _, ?_⟩
    apply Primrec.of_eq (f := fun a => (List.range (bound a + 1)).any
      (fun n => @decide (P a n) (hPdec (a, n))))
    · exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hb)) hP'
    · intro a
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
  have hbddForall : ∀ {α : Type} [Primcodable α] {P : α → ℕ → Prop}
      [∀ a n, Decidable (P a n)] {bound : α → ℕ},
      PrimrecPred (fun an : α × ℕ => P an.1 an.2) → Primrec bound →
      PrimrecPred (fun a => ∀ n ≤ bound a, P a n) := by
    intro α _ P _ bound hP hb
    obtain ⟨hPdec, hP'⟩ := hP
    refine ⟨fun a => Classical.propDecidable _, ?_⟩
    apply Primrec.of_eq (f := fun a => (List.range (bound a + 1)).all
      (fun n => @decide (P a n) (hPdec (a, n))))
    · exact Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp hb)) hP'
    · intro a
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
  have hdvd : PrimrecPred (fun p : ℕ × ℕ => p.1 ∣ p.2) := by
    have hequiv : ∀ p : ℕ × ℕ, (∃ m ≤ p.2, p.1 * m = p.2) ↔ p.1 ∣ p.2 := by
      intro p
      constructor
      · rintro ⟨m, -, hm⟩
        exact ⟨m, hm.symm⟩
      · rintro ⟨m, hm⟩
        by_cases h2 : p.2 = 0
        · exact ⟨0, by omega, by simp [h2]⟩
        · have h1 : 0 < p.1 := by
            by_contra hc
            push_neg at hc
            interval_cases h : p.1
            simp at hm
            omega
          refine ⟨m, ?_, hm.symm⟩
          calc m ≤ p.1 * m := Nat.le_mul_of_pos_left m h1
            _ = p.2 := hm.symm
    refine ⟨inferInstance, ?_⟩
    obtain ⟨hdec2, hprim⟩ := hbddExists (α := ℕ × ℕ) (P := fun p m => p.1 * m = p.2)
        (bound := fun p => p.2)
        (PrimrecRel.comp Primrec.eq
          (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd
    exact Primrec.of_eq hprim (fun p => decide_eq_decide.mpr (hequiv p))
  have hcop : PrimrecPred (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2) := by
    have hequiv : ∀ p : ℕ × ℕ,
        (∀ k ≤ p.1 + p.2, ¬ (k ∣ p.1 ∧ k ∣ p.2 ∧ k ≠ 1)) ↔
          Nat.Coprime p.1 p.2 := by
      intro p
      constructor
      · intro h
        by_cases hg : Nat.gcd p.1 p.2 = 0
        · rw [Nat.gcd_eq_zero_iff] at hg
          exact absurd ⟨by simp [hg.1], by simp [hg.2], by norm_num⟩
            (h 0 (by omega))
        · have hle : Nat.gcd p.1 p.2 ≤ p.1 + p.2 := by
            by_cases h1 : p.1 = 0
            · simp [h1, Nat.gcd_zero_left]
            · calc Nat.gcd p.1 p.2 ≤ p.1 :=
                    Nat.le_of_dvd (Nat.pos_of_ne_zero h1) (Nat.gcd_dvd_left _ _)
                _ ≤ p.1 + p.2 := by omega
          have := h (Nat.gcd p.1 p.2) hle
          by_contra hc
          exact this ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, hc⟩
      · intro h k _ hk
        exact hk.2.2 (Nat.eq_one_of_dvd_coprimes h hk.1 hk.2.1)
    refine ⟨inferInstance, ?_⟩
    obtain ⟨hdec2, hprim⟩ := hbddForall (α := ℕ × ℕ)
        (P := fun p k => ¬ (k ∣ p.1 ∧ k ∣ p.2 ∧ k ≠ 1))
        (bound := fun p => p.1 + p.2)
        (PrimrecPred.not (PrimrecPred.and
          (hdvd.comp (Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst)))
          (PrimrecPred.and
            (hdvd.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
            (PrimrecPred.not (PrimrecRel.comp Primrec.eq Primrec.snd
              (Primrec.const 1))))))
        (Primrec.nat_add.comp Primrec.fst Primrec.snd)
    exact Primrec.of_eq hprim (fun p => decide_eq_decide.mpr (hequiv p))
  have hleft : Primrec (fun p : ℕ => (Nat.unpair p).1) :=
    Primrec.nat_iff.mpr Nat.Primrec.left
  have hright : Primrec (fun p : ℕ => (Nat.unpair p).2) :=
    Primrec.nat_iff.mpr Nat.Primrec.right
  have hparity : PrimrecPred (fun u : ℕ => u % 2 = 0) :=
    PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  have haPrim : Primrec (fun u : ℕ => if u % 2 = 0 then u / 2 else u / 2 + 1) :=
    Primrec.ite hparity (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  have ha_encode : ∀ z : ℤ,
      (if Encodable.encode z % 2 = 0 then Encodable.encode z / 2
        else Encodable.encode z / 2 + 1) = z.natAbs := by
    intro z
    cases z with
    | ofNat n =>
      change (if 2 * n % 2 = 0 then 2 * n / 2 else 2 * n / 2 + 1) = n
      split <;> omega
    | negSucc n =>
      change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2
        else (2 * n + 1) / 2 + 1) = n + 1
      split <;> omega
  have hz_encode : ∀ u : ℕ,
      Encodable.encode (if u % 2 = 0 then ((u / 2 : ℕ) : ℤ)
        else -(((u / 2 : ℕ) : ℤ) + 1)) = u := by
    intro u
    by_cases h : u % 2 = 0
    · simp only [h, if_true]
      change 2 * (u / 2) = u
      omega
    · have h1 : u % 2 = 1 := by omega
      simp only [h, if_false]
      have hz : -(((u / 2 : ℕ) : ℤ) + 1) = Int.negSucc (u / 2) := by
        simp [Int.negSucc_eq]
      rw [hz]
      change 2 * (u / 2) + 1 = u
      omega
  have hz_natAbs : ∀ u : ℕ,
      (if u % 2 = 0 then ((u / 2 : ℕ) : ℤ)
        else -(((u / 2 : ℕ) : ℤ) + 1)).natAbs =
        if u % 2 = 0 then u / 2 else u / 2 + 1 := by
    intro u
    by_cases h : u % 2 = 0
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false, Int.natAbs_neg]
      have hcast : (((u / 2 : ℕ) : ℤ) + 1) = (((u / 2 + 1 : ℕ)) : ℤ) := by
        push_cast
        ring
      rw [hcast]
      exact rfl
  have hz_of_encode : ∀ z : ℤ,
      (if Encodable.encode z % 2 = 0 then ((Encodable.encode z / 2 : ℕ) : ℤ)
        else -(((Encodable.encode z / 2 : ℕ) : ℤ) + 1)) = z := by
    intro z
    cases z with
    | ofNat n =>
      change (if 2 * n % 2 = 0 then ((2 * n / 2 : ℕ) : ℤ)
        else -(((2 * n / 2 : ℕ) : ℤ) + 1)) = (n : ℤ)
      simp
    | negSucc n =>
      change (if (2 * n + 1) % 2 = 0 then (((2 * n + 1) / 2 : ℕ) : ℤ)
        else -((((2 * n + 1) / 2 : ℕ) : ℤ) + 1)) = Int.negSucc n
      have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
      rw [if_neg hodd, show (2 * n + 1) / 2 = n by omega]
      simp [Int.negSucc_eq]
  have hpairCode : ∀ q : ℚ, @Encodable.encode ℚ Rat.instEncodable q =
      Nat.pair (Encodable.encode q.num) q.den := fun q => rfl
  have hVchar : ∀ p : ℕ,
      (0 < (Nat.unpair p).2 ∧ Nat.Coprime
        (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
          else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) ↔
        p ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) := by
    intro p
    constructor
    · rintro ⟨hpos, hcop⟩
      refine ⟨⟨if (Nat.unpair p).1 % 2 = 0 then (((Nat.unpair p).1 / 2 : ℕ) : ℤ)
          else -((((Nat.unpair p).1 / 2 : ℕ) : ℤ) + 1),
        (Nat.unpair p).2, by omega, ?_⟩, ?_⟩
      · rw [hz_natAbs]
        exact hcop
      · show Nat.pair (Encodable.encode
            (if (Nat.unpair p).1 % 2 = 0 then (((Nat.unpair p).1 / 2 : ℕ) : ℤ)
              else -((((Nat.unpair p).1 / 2 : ℕ) : ℤ) + 1))) (Nat.unpair p).2 = p
        rw [hz_encode]
        exact Nat.pair_unpair p
    · rintro ⟨q, rfl⟩
      rw [hpairCode, Nat.unpair_pair]
      exact ⟨q.den_pos, by rw [ha_encode]; exact q.reduced⟩
  have hVprim : PrimrecPred (fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
      (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
        else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) :=
    PrimrecPred.and
      (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) hright)
      (hcop.comp (Primrec.pair (haPrim.comp hleft) hright))
  have hcountPrim : Primrec (fun n : ℕ => Nat.count
      (fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
        (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
          else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) n) := by
    have hcountEq : ∀ n : ℕ, Nat.count
        (fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
          (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
            else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) n =
        ((List.range n).map (fun p => if (0 < (Nat.unpair p).2 ∧ Nat.Coprime
          (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
            else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) then 1 else 0)).sum := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.count_succ, ih, List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    apply Primrec.of_eq (f := fun n => ((List.range n).map
      (fun p => if (0 < (Nat.unpair p).2 ∧ Nat.Coprime
        (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
          else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) then 1 else 0)).sum)
    · exact Primrec.list_sum (Primrec.list_map Primrec.list_range
        (Primrec.ite (hVprim.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)))
    · intro n
      exact (hcountEq n).symm
  have hformula : ∀ q : ℚ, @Encodable.encode ℚ Rat.instDenumerable.toEncodable q =
      Nat.count (fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
        (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
          else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2)
        (@Encodable.encode ℚ Rat.instEncodable q) := by
    intro q
    have h1 : @Encodable.encode ℚ Rat.instDenumerable.toEncodable q =
        @Nat.count (· ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (Encodable.decidableRangeEncode ℚ)
          (@Encodable.encode ℚ Rat.instEncodable q) := rfl
    rw [h1, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ => (hVchar p).symm
  have hVpair : ∀ q : ℚ, 0 < (Nat.unpair (@Encodable.encode ℚ Rat.instEncodable q)).2 ∧
      Nat.Coprime (if (Nat.unpair (@Encodable.encode ℚ Rat.instEncodable q)).1 % 2 = 0
        then (Nat.unpair (@Encodable.encode ℚ Rat.instEncodable q)).1 / 2
        else (Nat.unpair (@Encodable.encode ℚ Rat.instEncodable q)).1 / 2 + 1)
        (Nat.unpair (@Encodable.encode ℚ Rat.instEncodable q)).2 :=
    fun q => (hVchar _).mpr ⟨q, rfl⟩
  have hRprim : PrimrecPred (fun qp : ℚ × ℕ =>
      (0 < (Nat.unpair qp.2).2 ∧ Nat.Coprime
        (if (Nat.unpair qp.2).1 % 2 = 0 then (Nat.unpair qp.2).1 / 2
          else (Nat.unpair qp.2).1 / 2 + 1) (Nat.unpair qp.2).2) ∧
      Nat.count (fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
        (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
          else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) qp.2 =
        @Encodable.encode ℚ Rat.instDenumerable.toEncodable qp.1) :=
    PrimrecPred.and (hVprim.comp Primrec.snd)
      (PrimrecRel.comp Primrec.eq (hcountPrim.comp Primrec.snd)
        (Primrec.encode.comp Primrec.fst))
  have hpairComp : Computable (fun q : ℚ => @Encodable.encode ℚ Rat.instEncodable q) := by
    obtain ⟨hdec, hRprim'⟩ := hRprim
    have hpart : Partrec (fun q : ℚ => Nat.rfind
        ((fun p : ℕ => Part.some (@decide _ (hdec (q, p)))) : ℕ →. Bool)) :=
      Partrec.rfind hRprim'.to_comp.partrec
    have hrfindEq : ∀ q : ℚ, Nat.rfind
        ((fun p : ℕ => Part.some (@decide _ (hdec (q, p)))) : ℕ →. Bool) =
        Part.some (@Encodable.encode ℚ Rat.instEncodable q) := by
      intro q
      rw [Part.eq_some_iff]
      refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
      · rw [Part.mem_some_iff]
        exact (decide_eq_true ⟨hVpair q, (hformula q).symm⟩).symm
      · intro m hm
        rw [Part.mem_some_iff]
        apply Eq.symm
        rw [decide_eq_false_iff_not]
        rintro ⟨hVm, hcount⟩
        have huniq : m = @Encodable.encode ℚ Rat.instEncodable q := by
          have e1 := Nat.nth_count (p := fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
            (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
              else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) hVm
          have e2 := Nat.nth_count (p := fun p : ℕ => 0 < (Nat.unpair p).2 ∧ Nat.Coprime
            (if (Nat.unpair p).1 % 2 = 0 then (Nat.unpair p).1 / 2
              else (Nat.unpair p).1 / 2 + 1) (Nat.unpair p).2) (hVpair q)
          rw [hcount, hformula q] at e1
          rw [e1] at e2
          exact e2
        omega
    have hfun : (fun q : ℚ => Nat.rfind
        ((fun p : ℕ => Part.some (@decide _ (hdec (q, p)))) : ℕ →. Bool)) =
        fun q : ℚ => Part.some (@Encodable.encode ℚ Rat.instEncodable q) :=
      funext hrfindEq
    rw [hfun] at hpart
    exact hpart
  have hzPrim : Primrec (fun u : ℕ => if u % 2 = 0 then ((u / 2 : ℕ) : ℤ)
      else -(((u / 2 : ℕ) : ℤ) + 1)) := by
    have hcast : Primrec (fun n : ℕ => ((n : ℤ))) :=
      (diffcomp Primrec.id (Primrec.const 0)).of_eq (fun n => by simp)
    have hneg : Primrec (fun z : ℤ => -z) :=
      (subcomp (Primrec.const 0) Primrec.id).of_eq (fun z => by simp)
    exact Primrec.ite hparity
      (hcast.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
      (hneg.comp (addcomp (hcast.comp
        (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) (Primrec.const 1)))
  have numcomp : Computable (fun q : ℚ => q.num) :=
    ((hzPrim.comp hleft).to_comp.comp hpairComp).of_eq (fun q => by
      simp only [hpairCode, Nat.unpair_pair, hz_of_encode])
  have dencomp : Computable (fun q : ℚ => q.den) :=
    (hright.to_comp.comp hpairComp).of_eq (fun q => by
      simp only [hpairCode, Nat.unpair_pair])
  exact ⟨numcomp, dencomp, addcomp, subcomp, mulcomp, diffcomp⟩

theorem m14Det : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => decide ((-(((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) ^ 2 * ((a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) - 8 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) ^ 3 - 27 * (((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) ^ 2 + 9 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2)) = 0)) := by
  obtain ⟨numcomp, dencomp, addcomp, subcomp, mulcomp, diffcomp⟩ := m14Encoding
  have addC : ∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Computable f → Computable g → Computable (fun z => f z + g z) := by
    intro α _ f g hf hg
    exact (addcomp Primrec.fst Primrec.snd).to_comp.comp (Computable.pair hf hg)
  have subC : ∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Computable f → Computable g → Computable (fun z => f z - g z) := by
    intro α _ f g hf hg
    exact (subcomp Primrec.fst Primrec.snd).to_comp.comp (Computable.pair hf hg)
  have mulC : ∀ {α : Type} [Primcodable α] {f g : α → ℤ},
      Computable f → Computable g → Computable (fun z => f z * g z) := by
    intro α _ f g hf hg
    exact (mulcomp Primrec.fst Primrec.snd).to_comp.comp (Computable.pair hf hg)
  have powC : ∀ {α : Type} [Primcodable α] {f : α → ℤ},
      Computable f → ∀ k : ℕ, Computable (fun z => f z ^ k) := by
    intro α _ f hf k
    induction k with
    | zero => simpa using (Computable.const (α := α) (1 : ℤ))
    | succ k ih => simpa only [pow_succ] using mulC ih hf
  have castC : Computable (fun n : ℕ => ((n : ℤ))) :=
    ((diffcomp Primrec.id (Primrec.const 0)).of_eq (fun n => by simp)).to_comp
  have p1 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => a.1) := Computable.fst
  have p2 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => a.2.1) := Computable.fst.comp Computable.snd
  have p3 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => a.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have p4 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => a.2.2.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have p6 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => a.2.2.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hn1 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.1).num) := numcomp.comp p1
  have hd1 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.1).den : ℤ)) := castC.comp (dencomp.comp p1)
  have hn2 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.2.1).num) := numcomp.comp p2
  have hd2 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.2.1).den : ℤ)) := castC.comp (dencomp.comp p2)
  have hn3 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.2.2.1).num) := numcomp.comp p3
  have hd3 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.2.2.1).den : ℤ)) := castC.comp (dencomp.comp p3)
  have hn4 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.2.2.2.1).num) := numcomp.comp p4
  have hd4 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.2.2.2.1).den : ℤ)) := castC.comp (dencomp.comp p4)
  have hn6 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.2.2.2.2).num) := numcomp.comp p6
  have hd6 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.2.2.2.2).den : ℤ)) := castC.comp (dencomp.comp p6)
  have hB2 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) := by
    exact addC (mulC (powC hn1 2) hd2)
      (mulC (mulC (Computable.const 4) hn2) (powC hd1 2))
  have hB4 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => 2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) := by
    exact addC (mulC (mulC (mulC (Computable.const 2) hn4) hd1) hd3)
      (mulC (mulC hn1 hn3) hd4)
  have hB6 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) := by
    exact addC (mulC (powC hn3 2) hd6)
      (mulC (mulC (Computable.const 4) hn6) (powC hd3 2))
  have hB8 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => (a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) := by
    exact subC (addC (subC (addC
      (mulC (mulC (powC hn1 2) hn6)
        (mulC (mulC hd2 (powC hd3 2)) (powC hd4 2)))
      (mulC (mulC (mulC (Computable.const 4) hn2) hn6)
        (mulC (mulC (powC hd1 2) (powC hd3 2)) (powC hd4 2))))
      (mulC (mulC (mulC hn1 hn3) hn4)
        (mulC (mulC (mulC (mulC hd1 hd2) hd3) hd4) hd6)))
      (mulC (mulC hn2 (powC hn3 2))
        (mulC (mulC (powC hd1 2) (powC hd4 2)) hd6)))
      (mulC (powC hn4 2)
        (mulC (mulC (mulC (powC hd1 2) hd2) (powC hd3 2)) hd6))
  have hC1 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) := by
    exact mulC (mulC (powC hd3 2) hd4) hd6
  have hC2 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) := by
    exact mulC (mulC (mulC (powC hd1 3) (powC hd2 3)) hd3) (powC hd6 2)
  have hC3 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) := by
    exact mulC (mulC (powC hd1 6) (powC hd2 3)) (powC hd4 3)
  have hC4 : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => ((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) := by
    exact mulC (mulC (mulC (mulC (powC hd1 3) (powC hd2 2)) hd3)
      (powC hd4 2)) hd6
  have negC : ∀ {α : Type} [Primcodable α] {f : α → ℤ},
      Computable f → Computable (fun z => - f z) := by
    intro α _ f hf
    exact (subC (Computable.const 0) hf).of_eq (fun z => by simp)
  have hF : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => -(((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) ^ 2 * ((a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) - 8 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) ^ 3 - 27 * (((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) ^ 2 + 9 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2)) :=
    addC (subC (subC
      (mulC (mulC (negC hC1) (powC hB2 2)) hB8)
      (mulC (mulC (Computable.const 8) hC2) (powC hB4 3)))
      (mulC (mulC (Computable.const 27) hC3) (powC hB6 2)))
      (mulC (mulC (mulC (mulC (Computable.const 9) hC4) hB2) hB4) hB6)
  have hdetGen : ∀ {α : Type} [Primcodable α] {f : α → ℤ},
      Computable f → Computable (fun a => decide (f a = 0)) :=
    fun hf => Computable₂.comp Primrec.eq.decide.to_comp hf (Computable.const 0)
  have hdet : Computable (fun a : (ℚ × ℚ × ℚ × ℚ × ℚ) => decide ((-(((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) ^ 2 * ((a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) - 8 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) ^ 3 - 27 * (((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) ^ 2 + 9 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2)) = 0)) :=
    hdetGen hF
  exact hdet

set_option maxHeartbeats 400000 in
theorem Conjectures.CenterManuscripts.RankCertifiedFromStagesCertificates : ((∃ lo : (ℚ × ℚ × ℚ × ℚ × ℚ) × ℕ → ℕ, Computable lo ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), (¬ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic → ∀ s : ℕ, lo (a, s) = 0) ∧ ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], Monotone (fun s : ℕ => lo (a, s)) ∧ (∀ s : ℕ, lo (a, s) ≤ Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) ∧ ∃ N : ℕ, ∀ s : ℕ, s ≥ N → lo (a, s) = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point) → (∃ test : (ℚ × ℚ × ℚ × ℚ × ℚ) × ℕ × ℕ → Bool, Computable test ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) → ∀ k : ℕ, ((∃ s : ℕ, test (a, k, s) = true) ↔ analyticOrderAt L 1 ≤ (k : ℕ∞))) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)) → ((∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), (¬ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic → r a = 0) ∧ ∀ [h : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic], r a = Module.finrank ℤ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).toAffine.Point ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).LSeries s) ∧ analyticOrderAt L 1 = (r a : ℕ∞)))) := by
  classical
  have detector : (∃ det : (ℚ × ℚ × ℚ × ℚ × ℚ) → Bool, Computable det ∧ ∀ a : (ℚ × ℚ × ℚ × ℚ × ℚ), det a = true ↔ ¬ (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).IsElliptic) := by
    refine ⟨_,m14Det,?_⟩
    have hFid := m14RankCertifiedFid
    intro a
    apply Iff.symm
    have hL : ((a.1.den : ℚ) ^ 6 * (a.2.1.den : ℚ) ^ 3 * (a.2.2.1.den : ℚ) ^ 4
        * (a.2.2.2.1.den : ℚ) ^ 3 * (a.2.2.2.2.den : ℚ) ^ 2) ≠ 0 := by
      positivity
    constructor
    · intro hne
      have hΔ0 : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).Δ = 0 := by
        by_contra hcon
        exact hne ⟨isUnit_iff_ne_zero.mpr hcon⟩
      have hF0 : (-(((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) ^ 2 * ((a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) - 8 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) ^ 3 - 27 * (((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) ^ 2 + 9 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2)) = 0 := by
        have := hFid a
        rw [hΔ0, mul_zero] at this
        exact_mod_cast this
      exact decide_eq_true hF0
    · intro hd hEll
      have hΔne : (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).Δ ≠ 0 :=
        hEll.isUnit.ne_zero
      have hFne : (-(((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) ^ 2 * ((a.1).num^2 * (a.2.2.2.2).num * (((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) + 4 * (a.2.1).num * (a.2.2.2.2).num * (((a.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2) - (a.1).num * (a.2.2.1).num * (a.2.2.2.1).num * (((a.1).den : ℤ) * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)) + (a.2.1).num * (a.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) - (a.2.2.2.1).num^2 * (((a.1).den : ℤ)^2 * ((a.2.1).den : ℤ) * ((a.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ))) - 8 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^3 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.2).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) ^ 3 - 27 * (((a.1).den : ℤ)^6 * ((a.2.1).den : ℤ)^3 * ((a.2.2.2.1).den : ℤ)^3) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2) ^ 2 + 9 * (((a.1).den : ℤ)^3 * ((a.2.1).den : ℤ)^2 * ((a.2.2.1).den : ℤ) * ((a.2.2.2.1).den : ℤ)^2 * ((a.2.2.2.2).den : ℤ)) * ((a.1).num^2 * ((a.2.1).den : ℤ) + 4 * (a.2.1).num * ((a.1).den : ℤ)^2) * (2 * (a.2.2.2.1).num * ((a.1).den : ℤ) * ((a.2.2.1).den : ℤ) + (a.1).num * (a.2.2.1).num * ((a.2.2.2.1).den : ℤ)) * ((a.2.2.1).num^2 * ((a.2.2.2.2).den : ℤ) + 4 * (a.2.2.2.2).num * ((a.2.2.1).den : ℤ)^2)) ≠ 0 := by
        intro hF0
        have h0 : (0 : ℚ) = ((a.1.den : ℚ) ^ 6 * (a.2.1.den : ℚ) ^ 3
            * (a.2.2.1.den : ℚ) ^ 4 * (a.2.2.2.1.den : ℚ) ^ 3
            * (a.2.2.2.2.den : ℚ) ^ 2)
            * (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ).Δ := by
          rw [← hFid a]
          exact_mod_cast hF0.symm
        exact hΔne ((mul_eq_zero.mp h0.symm).resolve_left hL)
      exact hFne (of_decide_eq_true hd)
  obtain ⟨det,cd,hd⟩ := detector
  rintro ⟨lo,cl,hl⟩ ⟨test,ct,ht⟩ hL
  let A := ℚ × ℚ × ℚ × ℚ × ℚ
  let E (a : A) : WeierstrassCurve ℚ := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
  let P (a : A) (n : ℕ) := det a = true ∨ test (a,lo (a,n.unpair.1),n.unpair.2) = true
  have hp : ComputablePred (fun p : A × ℕ => P p.1 p.2) := by
    refine ComputablePred.computable_iff.mpr ⟨fun p => cond (det p.1) true (test (p.1,lo (p.1,p.2.unpair.1),p.2.unpair.2)), ?_, ?_⟩
    · have cu : Computable (fun p : A × ℕ => p.2.unpair) := Computable.unpair.comp Computable.snd
      exact Computable.cond (cd.comp Computable.fst) (Computable.const true)
        (ct.comp (Computable.fst.pair ((cl.comp (Computable.fst.pair (Computable.fst.comp cu))).pair (Computable.snd.comp cu))))
    · funext p
      apply propext
      cases h : det p.1 <;> simp [P,h]
  have ex : ∀ a, ∃ n, P a n := by
    intro a
    by_cases h : (E a).IsElliptic
    · obtain ⟨L,hlm,hle,ho⟩ := hL (E a)
      obtain ⟨N,hN⟩ := (hl a).2.2.2
      obtain ⟨s,hs⟩ := (ht a L hlm hle (lo (a,N))).mpr (by rw [ho, hN N le_rfl])
      exact ⟨Nat.pair N s, Or.inr (by simp only [Nat.unpair_pair]; exact hs)⟩
    · exact ⟨0, Or.inl ((hd a).mpr h)⟩
  have cc := Computable.find (P := P) hp ex
  let r (a : A) := lo (a, (Nat.find (ex a)).unpair.1)
  refine ⟨r, cl.comp (Computable.id.pair (Computable.fst.comp (Computable.unpair.comp cc))), fun a => ⟨fun h => (hl a).1 h _, ?_⟩⟩
  intro h
  obtain ⟨L,hlm,hle,ho⟩ := hL (E a)
  have hs := (Nat.find_spec (ex a)).resolve_left (fun hh => (hd a).mp hh h)
  have hle' := (ht a L hlm hle (r a)).mp ⟨_,hs⟩
  rw [ho] at hle'
  have he : r a = Module.finrank ℤ (E a).toAffine.Point :=
    le_antisymm ((hl a).2.2.1 _) (by exact_mod_cast hle')
  exact ⟨he,L,hlm,hle,ho.trans (congrArg (fun k : ℕ => (k : ℕ∞)) he.symm)⟩


