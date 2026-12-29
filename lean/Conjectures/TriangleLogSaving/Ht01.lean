import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTConclusion

/-!
# Homometric hosts on a binary cycle

The binary sort computes the entire family of branching patterns admitted
by a host. Reflection switches on four-point rows preserve autocorrelations
and all counts modulo the quarter period. Three sections of the array give
the two desired sorted profiles once a bounded middle layer can be split.

The split has two coupled statements. One permits a residual word, while
the other protects a vacancy. Binary carries determine which one to use.
A simultaneous induction glues complete low-digit solutions into shorter
tails. Seven small boundary instances use explicitly supplied witnesses
verified by kernel reduction. The central split works at every dimension
at least eleven other than powers of two.
-/

theorem Conjectures.TriangleLogSaving.Ht01 : (open scoped Classical in
∀ d₀ : ℕ, ∃ d : ℕ, d₀ ≤ d ∧ 3 ≤ d ∧
 let M := 4^d
 let m := 2^d
 let I := Finset.range M
 let T := 3*M/4 - Nat.choose (2*d) d / 2
 let cnt := fun (X : Finset ℕ) (r : ℕ) => (X.filter fun x => x % (M/16) = r).card
 let cor := fun (X : Finset ℕ) (h : ℕ) => (X.filter fun x => (x+h) % M ∈ X).card
 let tiles := fun X : Finset ℕ => ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧
   A.card = m ∧ B.card = m ∧
   ((A ×ˢ B).image (fun p => (p.1+p.2) % M)) = I
 ∃ X Y : Finset ℕ, X ⊆ I ∧ Y ⊆ I ∧ X.card = T ∧ Y.card = T ∧
   (∀ r ∈ Finset.range (M/16), cnt X r = cnt Y r) ∧
   (∀ h ∈ I, cor X h = cor Y h) ∧ tiles X ∧ ¬ tiles Y) := by
  apply HT01.target_of_trials
  apply HT01.unbounded_of_odd_trials
  intro p hp ho
  obtain ⟨B, S₀, S₁, h⟩ := HT01.Lift.pairing_of_odd
    (HT01.Lift.restricted_pairing HT01.Lift.seven) hp ho
  exact HT01.trial_of_pairing hp h
