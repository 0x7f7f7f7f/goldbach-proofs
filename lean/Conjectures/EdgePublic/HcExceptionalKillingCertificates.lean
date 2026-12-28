import Conjectures.EdgePublic.HcExceptionalKillingCertificates.Tables
import Conjectures.EdgePublic.HcExceptionalKillingCertificates.Orth
import Conjectures.EdgePublic.HcExceptionalKillingCertificates.Transport
import Conjectures.EdgePublic.HcExceptionalKillingCertificates.Numeric
import Conjectures.EdgePublic.HcExceptionalKillingCertificates.Nondeg

theorem Conjectures.EdgePublic.HcExceptionalKillingCertificates : (by
  classical
  exact (∀ t : Fin 5,
    let n := if t.val = 0 then 2 else if t.val = 1 then 4 else if t.val = 2 then 6 else if t.val = 3 then 7 else 8
    let C : Matrix (Fin n) (Fin n) Int := fun i j =>
      if i = j then 2 else if t.val = 0 then
        (if i.val = 0 ∧ j.val = 1 then -3 else if i.val = 1 ∧ j.val = 0 then -1 else 0)
      else if t.val = 1 then
        (if i.val = 1 ∧ j.val = 2 then -2 else
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0)
      else if (i.val + 1 = j.val ∧ j.val < n - 1) ∨ (j.val + 1 = i.val ∧ i.val < n - 1) ∨
        (i.val = 2 ∧ j.val = n - 1) ∨ (j.val = 2 ∧ i.val = n - 1) then -1 else 0
    let step := fun U : Finset (Fin n → Int) =>
      U ∪ Finset.univ.biUnion (fun i : Fin n => U.image (fun r => fun j => r j - r i * C i j))
    let Φ := Nat.iterate step 240 (Finset.univ.image (fun i : Fin n => C i))
    let T : Matrix (Fin n) (Fin n) Int := fun i j => ∑ r ∈ Φ, r i * r j
    let h := fun i => T i i / 2
    let bad : Finset Nat := if t.val = 4 then {2, 3, 5} else {2, 3}
    (Φ.card = (if t.val = 0 then 12 else if t.val = 1 then 48 else if t.val = 2 then 72 else if t.val = 3 then 126 else 240)) ∧
    (C.det.natAbs = (if t.val = 2 then 3 else if t.val = 3 then 2 else 1)) ∧
    (step Φ = Φ) ∧ (∀ i, 2 ∣ T i i) ∧ (∀ i j, T i j = h i * C i j) ∧
    (T.det * C.det * (∏ i, h i) ≠ 0) ∧
    (∀ p : Nat, p.Prime → (p ∣ (T.det * C.det * (∏ i, h i)).natAbs ↔ p ∈ bad)) ∧
    (∀ (𝕜 : Type*) [Field 𝕜], (∀ p ∈ bad, (p : 𝕜) ≠ 0) →
      ∀ (N : Nat) (ρ : Fin N → Fin n → Int), Function.Injective ρ →
      (∀ r : (Fin n → Int), r ∈ Φ ↔ ∃ a, ρ a = r) →
      ∀ (o : Fin N → Fin N) (s : Fin n → Fin N),
      (∀ a j, ρ (o a) j = -ρ a j) → (∀ i j, ρ (s i) j = C i j) →
      ∀ (σ : Fin n → Equiv.Perm (Fin N)),
      (∀ i a j, ρ (σ i a) j = ρ a j - ρ a i * C i j) →
      ∀ ad : (Fin n ⊕ Fin N) → Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜,
      (∀ x y z, ad x y z = -ad z y x) →
      (∀ x y, ad x * ad y - ad y * ad x = ∑ z, (ad x z y) • ad z) →
      (∀ i x y, ad (Sum.inl i) x y =
        if x = y then (match x with | Sum.inl _ => 0 | Sum.inr a => (ρ a i : 𝕜)) else 0) →
      (∀ i x, ad (Sum.inr (s i)) x (Sum.inr (o (s i))) = if x = Sum.inl i then 1 else 0) →
      ∀ (P Q : Fin n → Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜) (ε : Fin n → Fin N → 𝕜),
      (∀ i, P i * Q i = 1 ∧ Q i * P i = 1) →
      (∀ i x, P i * ad x * Q i = ∑ y, (P i y x) • ad y) →
      (∀ i a j, P i (Sum.inl j) (Sum.inr a) = 0) →
      (∀ i a b, P i (Sum.inr b) (Sum.inr a) = if b = σ i a then ε i a else 0) →
      (∀ i a, ε i a * ε i (o a) = 1) →
      let G : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜 := fun x y => Matrix.trace (ad x * ad y)
      (∀ i j, G (Sum.inl i) (Sum.inl j) = (T i j : 𝕜)) ∧
      (∀ i a, G (Sum.inl i) (Sum.inr a) = 0 ∧ G (Sum.inr a) (Sum.inl i) = 0) ∧
      (∀ a b, (∃ j, ρ b j ≠ -ρ a j) → G (Sum.inr a) (Sum.inr b) = 0) ∧
      (∀ a, ∃ i, ρ a ∈ Nat.iterate step 240 {C i} ∧ G (Sum.inr a) (Sum.inr (o a)) = (h i : 𝕜)) ∧
      G.det ≠ 0 ∧
      (∀ (F : Type*) [Field F] (ι : F →+* 𝕜)
        (A : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) F)
        (Z : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜),
        Z.det ≠ 0 → A.map ι = Z.transpose * G * Z → A.det ≠ 0) ∧
      (∀ A B : Matrix (Fin n) (Fin n) Int, A * B = C →
        let Z : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜 := Matrix.fromBlocks (A.map (Int.castRingHom 𝕜)) 0 0 1
        (Z.transpose * G * Z).det ≠ 0)))) := by
  classical
  intro t n C step Φ T h bad
  have data : ExKill.Info C
      (if t.val = 0 then 12 else if t.val = 1 then 48 else if t.val = 2 then 72 else if t.val = 3 then 126 else 240)
      (ExKill.half t) := by
    change ExKill.Info (ExKill.cartan t) _ _
    fin_cases t
    · exact ExKill.certify ExKill.check2
    · exact ExKill.certify ExKill.check4
    · exact ExKill.certify ExKill.check6
    · exact ExKill.certify ExKill.check7
    · exact ExKill.certify ExKill.check8
  have prodT : ∀ i j, T i j = ExKill.half t i * C i j := data.values
  have diag (i) : T i i = 2 * ExKill.half t i := by rw [prodT, data.diag, mul_comm]
  have evenT (i) : 2 ∣ T i i := ⟨_,diag i⟩
  have e : h = ExKill.half t := by
    funext i
    change T i i / 2 = _
    rw [diag]
    omega
  obtain ⟨cd, nz, divs⟩ := ExKill.numeric t T prodT
  have hn : T.det * C.det * (∏ i, h i) ≠ 0 := by rw [e]; exact nz
  have hp : ∀ p : ℕ, p.Prime → (p ∣ (T.det * C.det * (∏ i, h i)).natAbs ↔ p ∈ bad) := by
    rw [e]
    exact divs
  refine ⟨data.count, cd, data.fixed, evenT, by rw [e]; exact prodT, hn, hp, ?_⟩
  intro K _ hk N ρ inj hr o s ho hs σ hσ ad hskew hjac hdiag hroot P Q ε hPQ hconj hbot hperm hε G
  have h2 : (2:K) ≠ 0 := by
    simpa using hk 2 (by unfold bad; split <;> simp)
  have h3 : (3:K) ≠ 0 := by
    simpa using hk 3 (by unfold bad; split <;> simp)
  obtain ⟨hcart,horth,hpair⟩ := ExKill.orth n C data.nonzero data.apart K h2 h3 N ρ inj hr ad hskew hjac hdiag
  have he := ExKill.transport n C data.diag evenT K h2 h3 N ρ inj hr o s ho hs σ hσ ad
    hskew hjac hdiag hroot P Q ε hPQ hconj hbot hperm hε hcart
  exact ⟨hcart, horth, hpair, he, ExKill.nondeg n C bad hn hp K hk N ρ inj o ho G hcart horth hpair he⟩
