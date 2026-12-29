import Mathlib


namespace STPar
open Finset

abbrev B := Finset (Fin 21)

theorem incidence (Y e : B) (he : e.card = 2) (F : Finset B) (hf : F ⊆ Y.powersetCard 4) :
    (∑ T ∈ (Y.powersetCard 3).filter (fun T => e ⊆ T), (F.filter (fun Q => T ⊆ Q)).card) =
      2 * (F.filter (fun Q => e ⊆ Q)).card := by
  classical
  simp only [card_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨hq,hc⟩ := mem_powersetCard.mp (hf hQ)
  rw [← card_filter]
  by_cases h : e ⊆ Q
  · have eq : (((Y.powersetCard 3).filter (fun T => e ⊆ T)).filter (fun T => T ⊆ Q)) =
        (Q.powersetCard 3).filter (fun T => e ⊆ T) := by
      ext T
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun ha => ⟨⟨ha.2,ha.1.1.2⟩,ha.1.2⟩,
        fun ha => ⟨⟨⟨ha.1.1.trans hq,ha.1.2⟩,ha.2⟩,ha.1.1⟩⟩
    rw [eq,card_filter_powersetCard_subset e Q 3 h (by omega),hc,he,ite_eq_left h]
    decide
  · rw [ite_eq_right h,mul_zero]
    exact card_filter_eq_zero_iff.mpr fun T ht htQ => h ((mem_filter.mp ht).2.trans htQ)

theorem cinj (Y : B) (L : Finset B) (hl : L ⊆ Y.powersetCard 4) (c : B → Fin 3)
    (hc : ∀ Q ∈ L, ∀ W ∈ L, (Q ∩ W).card = 3 → c Q ≠ c W) (T : B) (ht : T.card = 3) :
    Set.InjOn c ↑(L.filter (fun Q => T ⊆ Q)) := by
  intro Q hQ W hW he
  obtain ⟨hq,hq'⟩ := mem_filter.mp hQ
  obtain ⟨hw,hw'⟩ := mem_filter.mp hW
  have h1 := card_le_card (subset_inter hq' hw')
  have h2 := (mem_powersetCard.mp (hl hq)).2
  have h3 := (mem_powersetCard.mp (hl hw)).2
  have h4 : (Q ∩ W).card ≠ 3 := fun h => hc Q hq W hw h he
  have hi := eq_of_subset_of_card_le (inter_subset_left (s₁ := Q) (s₂ := W)) (by omega)
  exact eq_of_subset_of_card_le (by rw [← hi]; exact inter_subset_right) (by omega)

theorem localCount (Y : B) (L : Finset B) (hl : L ⊆ Y.powersetCard 4) (c : B → Fin 3)
    (hc : ∀ Q ∈ L, ∀ W ∈ L, (Q ∩ W).card = 3 → c Q ≠ c W) (T : B) (ht : T.card = 3)
    (hd : (L.filter (fun Q => T ⊆ Q)).card ∈ ({1, 3} : Finset ℕ)) (i : Fin 3) :
    (((L.filter (fun Q => c Q = i)).filter (fun Q => T ⊆ Q)).card) =
      (if (L.filter (fun Q => T ⊆ Q)).card = 3 then 1 else 0) +
      (if (L.filter (fun Q => T ⊆ Q)).card = 1 ∧ ∃ Q ∈ L, T ⊆ Q ∧ c Q = i then 1 else 0) := by
  classical
  let F := L.filter (fun Q => T ⊆ Q)
  have hi := cinj Y L hl c hc T ht
  have eq : (L.filter (fun Q => c Q = i)).filter (fun Q => T ⊆ Q) = F.filter (fun Q => c Q = i) := by
    ext Q
    simp only [F,mem_filter,and_comm,and_left_comm]
  rw [eq]
  have hle : (F.filter (fun Q => c Q = i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro Q hQ W hW
    exact hi (mem_filter.mp hQ).1 (mem_filter.mp hW).1
      ((mem_filter.mp hQ).2.trans (mem_filter.mp hW).2.symm)
  have hp : 0 < (F.filter (fun Q => c Q = i)).card ↔ ∃ Q ∈ L, T ⊆ Q ∧ c Q = i := by
    rw [card_pos]
    simp only [Finset.Nonempty,F,mem_filter,and_assoc]
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with h | h
  · rw [h]
    simp only [show (1:ℕ) ≠ 3 by decide, ite_false, true_and, zero_add, ← hp]
    split <;> omega
  · have hi' : F.image c = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn hi,card_univ,Fintype.card_fin]
      exact h.ge)
    obtain ⟨Q,hQ,hQi⟩ := mem_image.mp (show i ∈ F.image c by rw [hi']; exact mem_univ i)
    have hp' : 0 < (F.filter (fun Q => c Q = i)).card :=
      card_pos.mpr ⟨Q,mem_filter.mpr ⟨hQ,hQi⟩⟩
    rw [h]
    simp
    omega

theorem arith (r t : ℕ) (a b : Fin 3 → ℕ)
    (hr : r = 21 ∨ r = 24) (ht : 2*r = 16 + 2*t)
    (hs : (∑ i, a i) = r) (ha : ∀ i, 2*a i = t + b i) :
    ∀ i, 3 * a i = r ∧ b i ≤ 1 := by
  have hsum : a 0 + (a 1 + (a 2 + 0)) = r := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hs
    exact hs
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  intro i
  fin_cases i <;> simp <;> omega

end STPar

theorem Conjectures.SteinerFourFiveTwentyOne.EighteenPairParity : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 18 → ∀ L : Finset (Finset (Fin 21)), L ⊆ Y.powersetCard 4 →
      (∀ T ∈ Y.powersetCard 3, (L.filter (fun Q => T ⊆ Q)).card ∈ ({1, 3} : Finset ℕ)) →
      (∀ e ∈ Y.powersetCard 2, (L.filter (fun Q => e ⊆ Q)).card ∈ ({21, 24} : Finset ℕ)) →
      ∀ c : Finset (Fin 21) → Fin 3, (∀ Q ∈ L, ∀ W ∈ L, (Q ∩ W).card = 3 → c Q ≠ c W) →
      (∀ e ∈ Y.powersetCard 2, ∀ i : Fin 3,
        3 * (L.filter (fun Q => e ⊆ Q ∧ c Q = i)).card = (L.filter (fun Q => e ⊆ Q)).card) ∧
      (∀ e ∈ Y.powersetCard 2, ∀ i : Fin 3,
        ((Y.powersetCard 3).filter (fun T => e ⊆ T ∧
          (L.filter (fun Q => T ⊆ Q)).card = 1 ∧ ∃ Q ∈ L, T ⊆ Q ∧ c Q = i)).card ≤ 1)) := by
  classical
  intro Y hy L hl ht he c hc
  have hpair (e : Finset (Fin 21)) (h : e ∈ Y.powersetCard 2) (i : Fin 3) :
      3 * (L.filter (fun Q => e ⊆ Q ∧ c Q = i)).card = (L.filter (fun Q => e ⊆ Q)).card ∧
      ((Y.powersetCard 3).filter (fun T => e ⊆ T ∧
          (L.filter (fun Q => T ⊆ Q)).card = 1 ∧ ∃ Q ∈ L, T ⊆ Q ∧ c Q = i)).card ≤ 1 := by
    obtain ⟨hey,h2⟩ := Finset.mem_powersetCard.mp h
    let D := (Y.powersetCard 3).filter (fun T => e ⊆ T)
    let v := fun T : Finset (Fin 21) => (L.filter (fun Q => T ⊆ Q)).card
    let t := (D.filter (fun T => v T = 3)).card
    let r := (L.filter (fun Q => e ⊆ Q)).card
    let a := fun i : Fin 3 => (L.filter (fun Q => e ⊆ Q ∧ c Q = i)).card
    let b := fun i : Fin 3 => (D.filter (fun T => v T = 1 ∧ ∃ Q ∈ L, T ⊆ Q ∧ c Q = i)).card
    have hr : r = 21 ∨ r = 24 := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using he e h
    have hD : D.card = 16 := by
      unfold D
      rw [Finset.card_filter_powersetCard_subset e Y 3 hey (by omega),hy,h2]
      decide
    have htotal : 2*r = 16 + 2*t := by
      calc
        2*r = ∑ T ∈ D, v T := (STPar.incidence Y e h2 L hl).symm
        _ = ∑ T ∈ D, (1 + 2*(if v T = 3 then 1 else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro T hT
          have hv : v T = 1 ∨ v T = 3 := by
            simpa only [Finset.mem_insert,Finset.mem_singleton] using ht T (Finset.mem_filter.mp hT).1
          rcases hv with h' | h' <;> rw [h'] <;> decide
        _ = 16 + 2*t := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.card_filter,
            Finset.sum_const,hD,smul_eq_mul,mul_one]
    have hsum : (∑ j, a j) = r := by
      simpa only [Finset.filter_filter,Finset.mem_univ, and_true] using
        Finset.sum_card_fiberwise_eq_card_filter (L.filter (fun Q => e ⊆ Q)) Finset.univ c
    have ha (j : Fin 3) : 2*a j = t + b j := by
      let F := L.filter (fun Q => c Q = j)
      have hf : F ⊆ Y.powersetCard 4 := (Finset.filter_subset _ _).trans hl
      have heq : F.filter (fun Q => e ⊆ Q) = L.filter (fun Q => e ⊆ Q ∧ c Q = j) := by
        simp only [F,Finset.filter_filter,and_comm]
      calc
        2*a j = ∑ T ∈ D, (F.filter (fun Q => T ⊆ Q)).card := by
          rw [STPar.incidence Y e h2 F hf,heq]
        _ = t + b j := by
          unfold t b
          rw [Finset.card_filter (fun T => v T = 3),Finset.card_filter (fun T => v T = 1 ∧ ∃ Q ∈ L, T ⊆ Q ∧ c Q = j),
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro T hT
          have hm := (Finset.mem_filter.mp hT).1
          exact STPar.localCount Y L hl c hc T (Finset.mem_powersetCard.mp hm).2 (ht T hm) j
    have hres := STPar.arith r t a b hr htotal hsum ha i
    refine ⟨hres.1, ?_⟩
    have hbi := hres.2
    unfold b D at hbi
    rw [Finset.filter_filter] at hbi
    exact hbi
  exact ⟨fun e h i => (hpair e h i).1, fun e h i => (hpair e h i).2⟩
