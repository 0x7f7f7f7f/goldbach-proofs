import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

noncomputable section

open OAI.NumberTheory.RankCircuits.Assembly

theorem Conjectures.Bsd.ClosureHwLegalRouteLowFiberBound : ∀ {I E : Type} [Fintype I] [Fintype E] (S : Set Nat.Primes) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (T : Finset Nat.Primes), L.Legal S → (∀ a, (L.step a).q.1 ∈ T) → (∀ a, (L.step a).low ≠ (L.step a).high) ∧ (∀ a b, (L.step a).q.1 = (L.step b).q.1 → (L.step a).low = (L.step b).low → (L.step a).q = (L.step b).q) ∧ (∀ (j : I × Bool) (p0 : Nat.Primes) (s : Finset E), (∀ a ∈ s, (L.step a).low = j ∧ (L.step a).q.1 = p0) → (s.card : ℝ) ≤ 2 * (Fintype.card I : ℝ) - 1) ∧ (∀ (j : I × Bool) (s : Finset E), (∀ a ∈ s, (L.step a).low = j) → (s.card : ℝ) ≤ (T.card : ℝ) * (2 * (Fintype.card I : ℝ) - 1)) := by
  intro I E _instI _instE S L T hlegal hT
  classical
  have hne : ∀ a, (L.step a).low ≠ (L.step a).high :=
    fun a => (hlegal.route a a rfl).1
  have hq : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
      (L.step a).low = (L.step b).low → (L.step a).q = (L.step b).q :=
    fun a b hp hl => (hlegal.route a b hp).2 (Or.inl hl)
  have hstep : ∀ x y : OAI.NumberTheory.RankCircuits.Assembly.Step (I × Bool),
      x.q = y.q → x.low = y.low → x.high = y.high → x = y := by
    intro x y h1 h2 h3
    cases x with
    | mk qx lx hx =>
      cases y with
      | mk qy ly hy =>
        obtain rfl : qx = qy := h1
        obtain rfl : lx = ly := h2
        obtain rfl : hx = hy := h3
        rfl
  have herase : ∀ j : I × Bool,
      (Finset.univ.erase j).card = 2 * Fintype.card I - 1 := by
    intro j
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool]
    omega
  have hcast : ∀ j : I × Bool,
      ((Finset.univ.erase j).card : ℝ) = 2 * (Fintype.card I : ℝ) - 1 := by
    intro j
    have h1 : 1 ≤ Fintype.card I :=
      Fintype.card_pos_iff.mpr ⟨j.1⟩
    rw [herase j, Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card I)]
    push_cast
    ring
  have hhighne : ∀ (j : I × Bool) (a : E), (L.step a).low = j →
      (L.step a).high ≠ j := by
    intro j a ha hhigh
    exact hne a (by rw [ha, hhigh])
  refine ⟨hne, hq, ?_, ?_⟩
  · intro j p0 s hs
    have hle : s.card ≤ (Finset.univ.erase j).card := by
      apply Finset.card_le_card_of_injOn (f := fun a => (L.step a).high)
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
          and_true]
        exact hhighne j a (hs a ha).1
      · intro a ha b hb hab
        have hprime : (L.step a).q.1 = (L.step b).q.1 :=
          (hs a ha).2.trans (hs b hb).2.symm
        have hlow : (L.step a).low = (L.step b).low := by
          rw [(hs a ha).1, (hs b hb).1]
        exact hlegal.injective (hstep _ _ (hq a b hprime hlow) hlow hab)
    have hleR : (s.card : ℝ) ≤ ((Finset.univ.erase j).card : ℝ) := by
      exact_mod_cast hle
    rwa [hcast j] at hleR
  · intro j s hs
    have hle : s.card ≤ (T ×ˢ Finset.univ.erase j).card := by
      apply Finset.card_le_card_of_injOn
        (f := fun a => ((L.step a).q.1, (L.step a).high))
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨hT a, hhighne j a (hs a ha)⟩
      · intro a ha b hb hab
        have hab' : ((L.step a).q.1, (L.step a).high) =
            ((L.step b).q.1, (L.step b).high) := hab
        have hprime : (L.step a).q.1 = (L.step b).q.1 :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.1) hab'
        have hhigh : (L.step a).high = (L.step b).high :=
          congrArg (fun z : Nat.Primes × (I × Bool) => z.2) hab'
        have hlow : (L.step a).low = (L.step b).low := by
          rw [hs a ha, hs b hb]
        exact hlegal.injective (hstep _ _ (hq a b hprime hlow) hlow hhigh)
    have hleR : (s.card : ℝ) ≤ ((T ×ˢ Finset.univ.erase j).card : ℝ) := by
      exact_mod_cast hle
    rwa [Finset.card_product, Nat.cast_mul, hcast j] at hleR
