import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

open Encodable FieldSysCommon

theorem Conjectures.CenterManuscripts.HqqDenominatorGuardFromRationalRelations : (∀ n : ℕ, ∀ S : (Fin n → ℚ) → Prop, (REPred S ↔ ∃ m : ℕ, ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, ∀ x : (Fin n → ℚ), (S x ↔ ∃ w : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim x w) P = 0))) → (∀ S : ℕ → Prop, ComputablePred S → ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∀ p ∈ q.den.primeFactors, S p) ↔ ∃ x : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q x : Fin (m+1) → ℚ) P = 0)) := by
  intro hrel S hS
  obtain ⟨hdec, hScomp⟩ := hS
  haveI : DecidablePred S := hdec
  have hcert : ∀ x : Fin 1 → ℚ,
      (∀ p ∈ (x 0).den.primeFactors, S p) ↔
      ∃ a : ℤ, ∃ l : List ℕ, x 0 = mkRatSafe (a, l.prod) ∧
        Nat.Coprime a.natAbs l.prod ∧ ∀ p ∈ l, Nat.Prime p ∧ S p := by
    intro x
    constructor
    · intro hguard
      refine ⟨(x 0).num, (x 0).den.primeFactorsList, ?_, ?_, ?_⟩
      · rw [Nat.prod_primeFactorsList (x 0).den_ne_zero,
          mkRatSafe_eq_div (p := ((x 0).num, (x 0).den))
            ⟨(x 0).den_pos, (x 0).reduced⟩]
        exact (Rat.num_div_den (x 0)).symm
      · rw [Nat.prod_primeFactorsList (x 0).den_ne_zero]
        exact (x 0).reduced
      · intro p hp
        have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
        refine ⟨hprime, hguard p ?_⟩
        rw [Nat.mem_primeFactors]
        refine ⟨hprime, ?_, (x 0).den_ne_zero⟩
        have hdvd : p ∣ (x 0).den.primeFactorsList.prod := List.dvd_prod hp
        rwa [Nat.prod_primeFactorsList (x 0).den_ne_zero] at hdvd
    · rintro ⟨a, l, hx, hcop, hl⟩ p hp
      have hD : l.prod ≠ 0 := by
        intro hzero
        rw [List.prod_eq_zero_iff] at hzero
        exact (hl 0 hzero).1.ne_zero rfl
      have hden : (x 0).den = l.prod := by
        have hx' : x 0 = (a : ℚ) / ((l.prod : ℕ) : ℚ) := by
          rw [hx, mkRatSafe_eq_div (p := (a, l.prod)) ⟨Nat.pos_of_ne_zero hD, hcop⟩]
        have h1 : ((x 0).den : ℤ) = ((l.prod : ℕ) : ℤ) := by
          rw [hx']
          have h2 := Rat.den_div_eq_of_coprime (a := a) (b := ((l.prod : ℕ) : ℤ))
            (by exact_mod_cast Nat.pos_of_ne_zero hD)
            (by rw [Int.natAbs_natCast]; exact hcop)
          exact h2
        exact_mod_cast h1
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hprime, hdvd, -⟩ := hp
      rw [hden] at hdvd
      obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hprime).dvd_prod_iff).mp hdvd
      have hqprime : Nat.Prime q := (hl q hq).1
      have : p = q := (Nat.prime_dvd_prime_iff_eq hprime hqprime).mp hpq
      rw [this]
      exact (hl q hq).2
  have hRE : REPred (fun x : Fin 1 → ℚ => ∀ p ∈ (x 0).den.primeFactors, S p) := by
    have hprime : Primrec (fun p : ℕ => decide p.Prime) := by
      have hdvd : Primrec₂ (fun p k : ℕ => !decide (k ∣ p) || decide (k = 1)) := by
        have h1 : Primrec₂ (fun p k : ℕ => decide (p % k = 0)) :=
          (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd)
            (Primrec.const 0)).decide
        have h2 : Primrec₂ (fun p k : ℕ => decide (k = 1)) :=
          (Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide
        have h3 : Primrec₂ (fun p k : ℕ => !decide (p % k = 0) || decide (k = 1)) :=
          Primrec₂.comp Primrec.or (Primrec.not.comp h1) h2
        refine h3.of_eq fun p k => ?_
        by_cases hk : k = 0
        · subst hk
          by_cases hp : p = 0 <;> simp [hp]
        · simp [Nat.dvd_iff_mod_eq_zero]
      have hall : Primrec (fun p : ℕ =>
          (List.range p).all (fun k => !decide (k ∣ p) || decide (k = 1))) :=
        Primrec.list_all (Primrec.list_range.comp Primrec.id) hdvd
      have hge : Primrec (fun p : ℕ => decide (2 ≤ p)) :=
        (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).decide
      refine (Primrec₂.comp Primrec.and hge hall).of_eq fun p => ?_
      by_cases hp : p.Prime
      · have h2 : 2 ≤ p := hp.two_le
        have hall' : ∀ k ∈ List.range p, (!decide (k ∣ p) || decide (k = 1)) = true := by
          intro k hk
          rw [List.mem_range] at hk
          by_cases hd : k ∣ p
          · have hk1 : k = 1 := by
              rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hd) with h | h
              · exact h
              · omega
            simp [hk1]
          · simp [hd]
        simp [hp, h2, List.all_eq_true.mpr hall']
      · simp only [hp, decide_false]
        by_cases h2 : 2 ≤ p
        · rw [Nat.prime_def_lt] at hp
          push_neg at hp
          obtain ⟨k, hk2, hkp, hkd⟩ := hp h2
          have : ¬ (List.range p).all (fun k => !decide (k ∣ p) || decide (k = 1)) = true := by
            rw [List.all_eq_true]
            push_neg
            exact ⟨k, List.mem_range.mpr hk2, by simp [hkd, hkp]⟩
          simp [h2, this]
        · simp [h2]
    have hallS : Computable (fun l : List ℕ => l.all (fun p => decide (S p))) := by
      have hstep : Computable₂ (fun (_ : List ℕ) (q : ℕ × (List ℕ × Bool)) =>
          (q.2.1.tail,
            q.2.2 && (q.2.1.head?.map (fun p => decide (S p))).getD true)) := by
        refine Computable.pair
          (Primrec.list_tail.to_comp.comp
            (Computable.fst.comp (Computable.snd.comp Computable.snd))) ?_
        refine Computable₂.comp Primrec.and.to_comp
          (Computable.snd.comp (Computable.snd.comp Computable.snd)) ?_
        exact Computable.option_getD
          (Computable.option_map
            (Primrec.list_head?.to_comp.comp
              (Computable.fst.comp (Computable.snd.comp Computable.snd)))
            (show Computable (fun p : (List ℕ × (ℕ × (List ℕ × Bool))) × ℕ =>
                decide (S p.2)) from (hScomp.comp
              (Computable.snd : Computable
                (fun p : (List ℕ × (ℕ × (List ℕ × Bool))) × ℕ => p.2))).of_eq
              fun p => by by_cases h : S p.2 <;> simp [h]))
          (Computable.const true)
      have hrec := Computable.nat_rec
        (f := fun l : List ℕ => l.length)
        (g := fun l : List ℕ => (l, true))
        (h := fun (_ : List ℕ) (q : ℕ × (List ℕ × Bool)) =>
          (q.2.1.tail,
            q.2.2 && (q.2.1.head?.map (fun p => decide (S p))).getD true))
        Computable.list_length
        (Computable.pair Computable.id (Computable.const true)) hstep
      refine (Computable.snd.comp hrec).of_eq fun l => ?_
      have hiter : ∀ (k : ℕ) (x : List ℕ × Bool),
          Nat.rec (motive := fun _ => List ℕ × Bool) x
            (fun _ IH => (IH.1.tail,
              IH.2 && (IH.1.head?.map (fun p => decide (S p))).getD true)) k
          = (fun x : List ℕ × Bool => (x.1.tail,
              x.2 && (x.1.head?.map (fun p => decide (S p))).getD true))^[k] x := by
        intro k x
        induction k generalizing x with
        | zero => rfl
        | succ k ih =>
          show (fun x : List ℕ × Bool => (x.1.tail,
              x.2 && (x.1.head?.map (fun p => decide (S p))).getD true))
              (Nat.rec (motive := fun _ => List ℕ × Bool) x
                (fun _ IH => (IH.1.tail,
                  IH.2 && (IH.1.head?.map (fun p => decide (S p))).getD true)) k)
            = _
          rw [ih, Function.iterate_succ_apply']
      have hmain : ∀ (l : List ℕ) (acc : Bool),
          ((fun x : List ℕ × Bool => (x.1.tail,
              x.2 && (x.1.head?.map (fun p => decide (S p))).getD true))^[l.length]
            (l, acc)).2 = (acc && l.all (fun p => decide (S p))) := by
        intro l acc
        induction l generalizing acc with
        | nil => simp
        | cons p l ih =>
          rw [List.length_cons, Function.iterate_succ_apply]
          show ((fun x : List ℕ × Bool => (x.1.tail,
                x.2 && (x.1.head?.map (fun p => decide (S p))).getD true))^[l.length]
              (l, acc && decide (S p))).2 = _
          rw [ih]
          simp [List.all_cons, Bool.and_assoc]
      rw [hiter, hmain]
      simp
    have hallPrime : Computable (fun l : List ℕ => l.all (fun p => decide p.Prime)) :=
      (Primrec.list_all Primrec.id (show Primrec₂ (fun (_ : List ℕ) (p : ℕ) =>
          decide p.Prime) from hprime.comp Primrec.snd)).to_comp
    have hprod : Computable (fun l : List ℕ => l.prod) :=
      (Primrec.list_foldr Primrec.id (Primrec.const 1)
        (show Primrec₂ (fun (_ : List ℕ) (q : ℕ × ℕ) => q.1 * q.2) from
          Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp Primrec.snd))).to_comp.of_eq fun l => by
        simp [List.prod_eq_foldr]
    have hcheck : Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
        decide (t.1.1 0 = mkRatSafe (t.2.1, t.2.2.prod)) &&
        decide (Nat.Coprime t.2.1.natAbs t.2.2.prod) &&
        t.2.2.all (fun p => decide p.Prime) &&
        t.2.2.all (fun p => decide (S p))) := by
      have heval : Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) => t.1.1 0) :=
        (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.const (0 : Fin 1))).to_comp
      have hmk : Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
          mkRatSafe (t.2.1, t.2.2.prod)) :=
        primrec_mkRatSafe.to_comp.comp
          (Computable.pair (Computable.fst.comp Computable.snd)
            (hprod.comp (Computable.snd.comp Computable.snd)))
      have heq : Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
          decide (t.1.1 0 = mkRatSafe (t.2.1, t.2.2.prod))) :=
        Computable₂.comp Primrec.eq.decide.to_comp heval hmk
      have hcop : Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
          decide (Nat.Coprime t.2.1.natAbs t.2.2.prod)) := by
        have hdvd : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
            !decide (k ∣ p.1) || !decide (k ∣ p.2) || decide (k = 1)) := by
          have h1 : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
              decide (k ∣ p.1)) := by
            refine ((Primrec.eq.comp
              (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
              (Primrec.const 0)).decide).of_eq fun ⟨p, k⟩ => ?_
            simp [Nat.dvd_iff_mod_eq_zero]
          have h2 : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
              decide (k ∣ p.2)) := by
            refine ((Primrec.eq.comp
              (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
              (Primrec.const 0)).decide).of_eq fun ⟨p, k⟩ => ?_
            simp [Nat.dvd_iff_mod_eq_zero]
          have h3 : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
              decide (k = 1)) :=
            (Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide
          exact Primrec₂.comp Primrec.or
            (Primrec₂.comp Primrec.or (Primrec.not.comp h1) (Primrec.not.comp h2)) h3
        have hall : Primrec (fun p : ℕ × ℕ =>
            (List.range (p.1 + p.2 + 2)).all (fun k =>
              !decide (k ∣ p.1) || !decide (k ∣ p.2) || decide (k = 1))) :=
          Primrec.list_all
            (Primrec.list_range.comp
              (Primrec.nat_add.comp
                (Primrec.nat_add.comp Primrec.fst Primrec.snd)
                (Primrec.const 2))) hdvd
        have hcomp := hall.to_comp.comp
            (show Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
                (t.2.1.natAbs, t.2.2.prod)) from Computable.pair
              (primrec_int_natAbs.to_comp.comp
                (show Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
                    t.2.1) from Computable.fst.comp Computable.snd))
              (hprod.comp
                (show Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
                    t.2.2) from Computable.snd.comp Computable.snd)))
        refine hcomp.of_eq fun t => ?_
        show (List.range (t.2.1.natAbs + t.2.2.prod + 2)).all (fun k =>
            !decide (k ∣ t.2.1.natAbs) || !decide (k ∣ t.2.2.prod) ||
              decide (k = 1)) = decide (Nat.Coprime t.2.1.natAbs t.2.2.prod)
        by_cases hc : Nat.Coprime t.2.1.natAbs t.2.2.prod
        · rw [decide_eq_true hc, List.all_eq_true]
          simp only [List.mem_range]
          intro k _
          by_cases h1 : k ∣ t.2.1.natAbs <;> by_cases h2 : k ∣ t.2.2.prod
          · have hg : Nat.gcd t.2.1.natAbs t.2.2.prod = 1 := hc
            have hk : k ∣ 1 := hg ▸ Nat.dvd_gcd h1 h2
            simp [h1, h2, Nat.dvd_one.mp hk]
          · simp [h2]
          · simp [h1]
          · simp [h1]
        · rw [decide_eq_false hc, ← Bool.not_eq_true, List.all_eq_true]
          simp only [List.mem_range]
          push_neg
          have hbound : Nat.gcd t.2.1.natAbs t.2.2.prod
              < t.2.1.natAbs + t.2.2.prod + 2 := by
            by_cases hab : t.2.1.natAbs + t.2.2.prod = 0
            · have ha : t.2.1.natAbs = 0 := by omega
              have hb : t.2.2.prod = 0 := by omega
              simp [ha, hb]
            · have hle : Nat.gcd t.2.1.natAbs t.2.2.prod
                  ≤ t.2.1.natAbs + t.2.2.prod :=
                Nat.le_of_dvd (Nat.pos_of_ne_zero hab)
                  (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
              omega
          refine ⟨Nat.gcd t.2.1.natAbs t.2.2.prod, hbound, ?_⟩
          have hgcd : ¬ Nat.gcd t.2.1.natAbs t.2.2.prod = 1 := hc
          simp [Nat.gcd_dvd_left, Nat.gcd_dvd_right, hgcd]
      exact Computable₂.comp Primrec.and.to_comp
        (Computable₂.comp Primrec.and.to_comp
          (Computable₂.comp Primrec.and.to_comp heq hcop)
          (hallPrime.comp (Computable.snd.comp Computable.snd)))
        (hallS.comp (Computable.snd.comp Computable.snd))
    have hfun : Computable₂ (fun (x : Fin 1 → ℚ) (k : ℕ) =>
        (Encodable.decode k : Option (ℤ × List ℕ)).bind fun (a, l) =>
          if decide (x 0 = mkRatSafe (a, l.prod)) &&
              decide (Nat.Coprime a.natAbs l.prod) &&
              l.all (fun p => decide p.Prime) &&
              l.all (fun p => decide (S p))
            then some (a, l) else none) := by
      have hg : Computable (fun t : ((Fin 1 → ℚ) × ℕ) × (ℤ × List ℕ) =>
          if decide (t.1.1 0 = mkRatSafe (t.2.1, t.2.2.prod)) &&
              decide (Nat.Coprime t.2.1.natAbs t.2.2.prod) &&
              t.2.2.all (fun p => decide p.Prime) &&
              t.2.2.all (fun p => decide (S p))
            then some t.2 else none) :=
        (Computable.cond hcheck (Computable.option_some.comp Computable.snd)
          (Computable.const none)).of_eq fun t => by
          by_cases h : (decide (t.1.1 0 = mkRatSafe (t.2.1, t.2.2.prod)) &&
              decide (Nat.Coprime t.2.1.natAbs t.2.2.prod) &&
              t.2.2.all (fun p => decide p.Prime) &&
              t.2.2.all (fun p => decide (S p))) = true <;> simp [h]
      exact Computable.option_bind (Computable.decode.comp Computable.snd) hg
    refine (Partrec.rfindOpt hfun).dom_re.of_eq fun x => ?_
    rw [Nat.rfindOpt_dom, hcert x]
    constructor
    · rintro ⟨k, ⟨a, l⟩, hk⟩
      obtain ⟨⟨a', l'⟩, -, hk'⟩ := Option.bind_eq_some_iff.mp hk
      dsimp only at hk'
      split_ifs at hk' with hcond
      · injection hk' with hpair
        injection hpair with ha hl'
        subst ha; subst hl'
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        obtain ⟨⟨⟨hx, hcop⟩, hprime'⟩, hS'⟩ := hcond
        exact ⟨a', l', hx, hcop, fun p hp =>
          ⟨by simpa using hprime' p hp, by simpa using hS' p hp⟩⟩
    · rintro ⟨a, l, hx, hcop, hl⟩
      refine ⟨Encodable.encode (a, l), (a, l), ?_⟩
      have hcond : (decide (x 0 = mkRatSafe (a, l.prod)) &&
          decide (Nat.Coprime a.natAbs l.prod) &&
          l.all (fun p => decide p.Prime) &&
          l.all (fun p => decide (S p))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨⟨hx, hcop⟩, fun p hp => by simpa using (hl p hp).1⟩,
          fun p hp => by simpa using (hl p hp).2⟩
      simp only [Encodable.encodek, Option.bind_some, Option.mem_def,
        if_pos hcond]
  obtain ⟨m, P, hP⟩ := (hrel 1 _).mp hRE
  refine ⟨m, MvPolynomial.rename (Sum.elim (fun _ : Fin 1 => (0 : Fin (m + 1))) Fin.succ) P, fun q => ?_⟩
  rw [hP (fun _ : Fin 1 => q)]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [MvPolynomial.aeval_rename]
    have hfun : (Fin.cons q w : Fin (m + 1) → ℚ) ∘ Sum.elim (fun _ : Fin 1 => (0 : Fin (m + 1))) Fin.succ
        = Sum.elim (fun _ : Fin 1 => q) w := by
      funext s
      cases s with
      | inl a =>
        have : a = 0 := Fin.eq_zero a
        subst this
        simp
      | inr j => simp
    rw [hfun]
    exact hw
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [MvPolynomial.aeval_rename] at hw
    have hfun : (Fin.cons q w : Fin (m + 1) → ℚ) ∘ Sum.elim (fun _ : Fin 1 => (0 : Fin (m + 1))) Fin.succ
        = Sum.elim (fun _ : Fin 1 => q) w := by
      funext s
      cases s with
      | inl a =>
        have : a = 0 := Fin.eq_zero a
        subst this
        simp
      | inr j => simp
    rw [hfun] at hw
    exact hw
