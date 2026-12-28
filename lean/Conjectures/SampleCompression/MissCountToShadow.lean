import Mathlib
import Conjectures.SampleCompression.UniformRoundingS7ParametricCertificate

/- L3a-1. A nonempty family contains one row and hence at least
   choose(m,r) keys. In the certificate version U is identified with
   the actual count. S7 does not assert that such a table exists.
   S7, sub_34e32655eadab068fc53920eade4f949. -/
open Finset
theorem Conjectures.SampleCompression.MissCountToShadow : (by
  classical
  let Sm (X : Type) := Finset (X × Bool)
  let Cl (X : Type) := Set (X → Bool)
  let works {X : Type} (f : X → Bool) (S : Sm X) :=
      ∀ x y, (x,y) ∈ S → f x = y
  let real {X : Type} (H : Cl X) (S : Sm X) := ∃ h ∈ H, works h S
  let Hit {X : Type} (g : Sm X → X → Bool) (k : ℕ) (S : Sm X) :=
    ∃ T ⊆ S, T.card ≤ k ∧ works (g T) S
  let Miss {X : Type} [Fintype X] (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ) :=
    ((Finset.univ.filter fun T : Sm X => real H T ∧ ¬ Hit g r T).filter fun T => T.card = m).card
  let Local {X : Type} (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ) :=
    ∀ A : Finset (Sm X),
      (∀ T ∈ A, real H T ∧ T.card = m ∧ ¬ Hit g r T) →
      A.card ≤ 2^r * (A.biUnion fun T => T.powersetCard r).card
  exact ∀ (X : Type) [Fintype X] (H : Cl X) (g : Sm X → X → Bool) (r m : ℕ),
    (Miss H g r m ≤ 2^r * m.choose r → Local H g r m) ∧
    (∀ b n M S U C : ℕ, Miss H g r m = U → b ≤ 2^r * m.choose r + 1 →
      0 < r → r < m → n = 2*m+1 → U < b → U < M → M ≤ S →
      C + U = S → 1000*U < S → Local H g r m ∧ C = S-U ∧ S < C+b)) := by
  classical
  dsimp only
  intro X inst H g r m
  have useCount {V : Finset (Finset (X × Bool))} (bound : V.card ≤ 2^r * m.choose r)
      (A : Finset (Finset (X × Bool))) (sz : ∀ T ∈ A, T.card = m) (inc : A ⊆ V) :
      A.card ≤ 2^r * (A.biUnion fun T => T.powersetCard r).card := by
    by_cases h : A.Nonempty
    · obtain ⟨S,hS⟩ := h
      have sub : S.powersetCard r ⊆ A.biUnion (fun T => T.powersetCard r) := by
        intro t ht
        exact mem_biUnion.mpr ⟨S,hS,ht⟩
      have low := card_le_card sub
      rw [card_powersetCard,sz S hS] at low
      exact ((card_le_card inc).trans bound).trans (Nat.mul_le_mul_left _ low)
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _
  constructor
  · intro bound A hA
    apply useCount bound A (fun T ht => (hA T ht).2.1)
    intro T ht
    obtain ⟨hr,he,hn⟩ := hA T ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr,hn⟩,he⟩
  · intro b n M S U C hu cap h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨le,eq,lt,_⟩ :=
      Conjectures.SampleCompression.UniformRoundingS7ParametricCertificate b m r n M S U C h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨?_,eq,lt⟩
    intro A hA
    have bound := hu.le.trans (le.trans (show b-1 ≤ 2^r * m.choose r by omega))
    apply useCount bound A (fun T ht => (hA T ht).2.1)
    intro T ht
    obtain ⟨hr,he,hn⟩ := hA T ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr,hn⟩,he⟩
