import Mathlib

theorem Conjectures.MolsTen.ArbitraryPairMomentRectangleCertificate : ∀ (n : ℕ) (A B : Fin n → Fin n → Fin n),
  Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) →
  ∀ (S T : Finset (Fin n)) (e : ℕ),
    (∑ a, (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = a ∧ B p.1 p.2 ∈ T).card ^ e) = n * T.card ^ e ∧
    (∑ b, (Finset.univ.filter fun p : Fin n × Fin n => B p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ e) = n * S.card ^ e ∧
    (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T).card = S.card * T.card ∧
    (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ∉ S ∧ B p.1 p.2 ∉ T).card = (n - S.card) * (n - T.card) := by
  intro n A B hpair S T e
  have hrect : ∀ X Y : Fin n → Fin n → Fin n,
      Function.Injective (fun p : Fin n × Fin n => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S T : Finset (Fin n),
      (Finset.univ.filter fun p : Fin n × Fin n => X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card =
        S.card * T.card := by
    intro X Y h S T
    have hbij : Function.Bijective (fun p : Fin n × Fin n => (X p.1 p.2, Y p.1 p.2)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h, by simp⟩
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (X p.1 p.2, Y p.1 p.2))
    · intro p hp
      obtain ⟨-, hpS, hpT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨hpS, hpT⟩
    · intro p _ q _ hpq
      exact h hpq
    · intro t ht
      obtain ⟨htS, htT⟩ := Finset.mem_product.mp ht
      obtain ⟨p, hp⟩ := hbij.surjective t
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, ?_⟩, hp⟩
      · have h1 : X p.1 p.2 = t.1 := congrArg Prod.fst hp
        rw [h1]; exact htS
      · have h2 : Y p.1 p.2 = t.2 := congrArg Prod.snd hp
        rw [h2]; exact htT
  have hswap : ∀ X Y : Fin n → Fin n → Fin n,
      Function.Injective (fun p : Fin n × Fin n => (X p.1 p.2, Y p.1 p.2)) →
      Function.Injective (fun p : Fin n × Fin n => (Y p.1 p.2, X p.1 p.2)) :=
    fun X Y h p q hpq => h (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
  have hcomp2 : ∀ X Y : Fin n → Fin n → Fin n,
      Function.Injective (fun p : Fin n × Fin n => (X p.1 p.2, Y p.1 p.2)) →
      ∀ S T : Finset (Fin n),
      (Finset.univ.filter fun p : Fin n × Fin n =>
          X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T).card = (n - S.card) * (n - T.card) := by
    intro X Y h S T
    have hset : (Finset.univ.filter fun p : Fin n × Fin n =>
            X p.1 p.2 ∉ S ∧ Y p.1 p.2 ∉ T) =
          (Finset.univ.filter fun p : Fin n × Fin n =>
            X p.1 p.2 ∈ Sᶜ ∧ Y p.1 p.2 ∈ Tᶜ) := by
      ext p
      simp [Finset.mem_compl]
    rw [hset, hrect X Y h Sᶜ Tᶜ, Finset.card_compl, Finset.card_compl, Fintype.card_fin]
  have hmoment : ∀ (k : ℕ) (X Y : Fin n → Fin n → Fin n),
      Function.Injective (fun p : Fin n × Fin n => (X p.1 p.2, Y p.1 p.2)) →
      ∀ T : Finset (Fin n),
      (∑ a : Fin n, ((Finset.univ.filter fun p : Fin n × Fin n =>
          X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card) ^ k) = n * T.card ^ k := by
    intro k X Y h T
    have hfiber : ∀ a : Fin n,
        (Finset.univ.filter fun p : Fin n × Fin n =>
          X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card = T.card := by
      intro a
      have hset : (Finset.univ.filter fun p : Fin n × Fin n =>
            X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T) =
          (Finset.univ.filter fun p : Fin n × Fin n =>
            X p.1 p.2 ∈ ({a} : Finset (Fin n)) ∧ Y p.1 p.2 ∈ T) := by
        ext p
        simp
      rw [hset, hrect X Y h {a} T, Finset.card_singleton, one_mul]
    calc (∑ a : Fin n, ((Finset.univ.filter fun p : Fin n × Fin n =>
            X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card) ^ k)
        = ∑ _a : Fin n, T.card ^ k :=
          Finset.sum_congr rfl fun a _ => by rw [hfiber a]
      _ = n * T.card ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ⟨hmoment e A B hpair T, hmoment e B A (hswap A B hpair) S,
    hrect A B hpair S T, hcomp2 A B hpair S T⟩
