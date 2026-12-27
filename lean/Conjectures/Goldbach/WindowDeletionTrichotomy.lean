import Mathlib
import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowHorizon
import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowGame
import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowHistory

theorem Conjectures.Goldbach.WindowDeletionTrichotomy : (by
  classical
  exact ∀ (q s m r n k d : ℕ), 0 < k → k ≤ s → k ≤ q → d ≤ q →
    q = m*s+r → r ≤ s →
    let W := fun (a : ℕ → ℕ) (i : ℕ) => Finset.Ico (a i) (a i+q)
    let G := fun (a : ℕ → ℕ) => ∀ i, a i+s ≤ a (i+1)
    let U := fun (a : ℕ → ℕ) => Nat.rec (motive := fun _ => Finset ℕ) ∅
      (fun i S => let b := a i+d+(S.filter fun x => a i ≤ x).card
                  S ∪ Finset.Ico b (b+k))
    let game := fun (a : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ → Finset ℕ → Prop) (fun _ _ => True)
        (fun _ H i S => ∀ D : Finset ℕ, D.card ≤ d →
          ∃ X ∈ ((S ∩ W a i) \ D).powersetCard k, H (i+1) (S \ X))
    ((∀ a, G a → ∀ A : Fin n → Finset ℕ,
       (∀ i ∈ (Finset.univ : Finset (Fin n)), A i ⊆ W a i.val ∧ (W a i.val \ A i).card ≤ d) →
       ∃ f : (Σ _i : Fin n, Fin k) → ℕ, Function.Injective f ∧ ∀ z, f z ∈ A z.1) ↔
       ∀ t < n, ∃ j ≤ t, (t+1)*k + (j+1)*d ≤
          q + min (j*q) (min (t*s) (t*r+j*m*(s-r)))) ∧
    (∀ a, G a → (game a n 0 (Finset.range (a n+q)) ↔
       ∀ i < n, d + ((U a i).filter fun x => a i ≤ x).card + k ≤ q)) ∧
    ((∀ a, G a → ∀ i < n, ∀ F : ℕ → Finset ℕ,
       (∀ j < i, F j ⊆ W a j ∧ (F j).card = k) →
       (∀ j < i, ∀ h < j, Disjoint (F h) (F j)) →
       ∀ T ⊆ W a i, q ≤ T.card+d → k ≤ (T \ (Finset.range i).biUnion F).card) ↔
       (∑ j ∈ Finset.range n, min k (q-j*s)) + d ≤ q)) := by
  classical
  intro q s m r n k d hk hs hq hd hqr hr W G U game
  refine ⟨WindowDeletionTrichotomyWindowHorizon.criterion (s := s) (q := q) (n := n) (loss := d) hk hqr hr, ?_, ?_⟩
  · intro a ha
    have g (t i : ℕ) (S : Finset ℕ) : game a t i S ↔
        WindowDeletionTrichotomyReserveCover.win (WindowDeletionTrichotomyWindowGame.rows a q k d i t) S := by
      induction t generalizing i S with
      | zero => simp [game, WindowDeletionTrichotomyWindowGame.rows, WindowDeletionTrichotomyReserveCover.win]
      | succ t ih =>
        change (∀ D : Finset ℕ, D.card ≤ d →
          ∃ X ∈ ((S ∩ W a i) \ D).powersetCard k, game a t (i+1) (S \ X)) ↔ _
        simp only [ih, WindowDeletionTrichotomyWindowGame.rows, WindowDeletionTrichotomyReserveCover.win, WindowDeletionTrichotomyWindowGame.request, W]
    have u (i : ℕ) : U a i = WindowDeletionTrichotomyWindowTrace.used a k d i := by
      induction i with
      | zero => simp [U, WindowDeletionTrichotomyWindowTrace.used]
      | succ i ih =>
        change (U a i ∪ Finset.Ico (a i+d+WindowDeletionTrichotomyWindowTrace.height (U a i) (a i))
          (a i+d+WindowDeletionTrichotomyWindowTrace.height (U a i) (a i)+k)) = _
        rw [ih, WindowDeletionTrichotomyWindowTrace.used]
    have mono : Monotone a := monotone_nat_of_le_succ fun i =>
      (Nat.le_add_right ..).trans (ha i)
    rw [g, WindowDeletionTrichotomyWindowGame.game mono hk]
    simp only [u, WindowDeletionTrichotomyWindowTrace.load, WindowDeletionTrichotomyWindowTrace.height]
  · change _ ↔ WindowDeletionTrichotomyWindowReserve.need q s k n + d ≤ q
    constructor
    · intro h
      cases n with
      | zero => simpa [WindowDeletionTrichotomyWindowReserve.need] using hd
      | succ n =>
        by_contra! hn
        obtain ⟨F,hF,T,hT,hsize,hbad⟩ := WindowDeletionTrichotomyWindowHistory.sharp hk hq hs n
        have reg : G (fun i => i*s) := by
          intro i
          simp [Nat.succ_mul]
        exact hbad.not_ge (h _ reg n (Nat.lt_succ_self n) F hF.1 hF.2 T hT (by omega))
    · intro hw a ha i hi F hf hp T ht hc
      have hn : WindowDeletionTrichotomyWindowReserve.need q s k (i+1) ≤ WindowDeletionTrichotomyWindowReserve.need q s k n := by
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)
      have hz := WindowDeletionTrichotomyWindowReserve.stage (a := a) (A := W a) (F := F) (n := i) ha
        (fun _ => Finset.Subset.refl _) ⟨hf,hp⟩ hq
      have ht' : (T ∩ (Finset.range i).biUnion F).card ≤
          (W a i ∩ (Finset.range i).biUnion F).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_inter.mpr ⟨ht (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
      have he := Finset.card_sdiff_add_card_inter T ((Finset.range i).biUnion F)
      omega
