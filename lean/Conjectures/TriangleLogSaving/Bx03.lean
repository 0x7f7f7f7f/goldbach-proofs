import Conjectures.TriangleLogSaving.Bx03.Count
import Conjectures.TriangleLogSaving.Bx03.Entropy
import Conjectures.TriangleLogSaving.Bx03.Residues
import Conjectures.TriangleLogSaving.Bx03.MainAux

open Finset

theorem Conjectures.TriangleLogSaving.Bx03 : (open scoped Classical in
let R := fun n : ℕ => (Finset.range n).filter fun q =>
 n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let bit := fun a q : ℕ =>
 if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1
let I := fun n => Finset.range (R n).card
let A := fun q j => bit (Nat.nth Nat.Prime j) q
let last := fun n q => ((R n).filter fun r => q < r).card < 2
let tailRows := fun n => (R n).filter (last n)
let good := fun n =>
 let K := (R n).powerset.filter fun U =>
   ∀ j ∈ I n, (∑ q ∈ U, A q j) % 2 = 0
 2 ≤ (R n).card ∧ K.card = 2 ∧ ∀ U ∈ K, U.Nonempty → tailRows n ⊆ U
let Y := fun (n : ℕ) (X : Finset ℕ) (q : ℕ) =>
 (bit 2 (n-q) + ∑ j ∈ X, A q j) % 2
let H := fun n => (I n).powerset.filter fun X =>
 ∀ q ∈ R n, ¬ last n q → Y n X q = 0
let sign := fun n =>
 (∑ X ∈ H n, (-1:ℝ)^(∑ q ∈ tailRows n, Y n X q))/((H n).card:ℝ)
let ent := fun (n : ℕ) (U : Finset ℕ) =>
 let w := fun V : Finset ℕ =>
   (((H n).filter fun X => U.filter (fun q => Y n X q = 1) = V).card:ℝ) / (H n).card
 (∑ V ∈ U.powerset, -(w V * Real.log (w V)))
∀ n : ℕ, 4 ≤ n → n % 24 = 2 → good n →
 (H n).Nonempty ∧
 (∀ q ∈ tailRows n, 2*((H n).filter fun X => Y n X q = 1).card = (H n).card) ∧
 (∑ q ∈ tailRows n, ent n {q}) - ent n (tailRows n) = Real.log 2 ∧
 sign n = (if Nat.Prime (n-3) then -1 else 1)) := by
  classical
  intro R bit I A last tailRows good Y H sign ent n hn hn24 g
  let K := (R n).powerset.filter fun U => ∀ j ∈ I n, (∑ q ∈ U, A q j) % 2 = 0
  change 2 ≤ (R n).card ∧ K.card = 2 ∧ ∀ U ∈ K, U.Nonempty → tailRows n ⊆ U at g
  obtain ⟨hc,hK,hAll⟩ := g
  have htail : (tailRows n).card = 2 := BX.tail (R n) hc
  have hb := BX.balanced BX.count (R n) (I n) (last n) A (fun q => bit 2 (n-q)) htail
    (fun U h k => hAll U (mem_filter.mpr ⟨mem_powerset.mpr h,k⟩))
  refine ⟨hb.1, hb.2, ?_⟩
  have Uex : ∃ U ∈ K, U.Nonempty := by
    by_contra! bad
    have hs : K ⊆ ({∅} : Finset (Finset ℕ)) := by
      intro U hu
      rw [mem_singleton]
      exact bad U hu
    have := card_le_card hs
    simp [hK] at this
  obtain ⟨U,hU,hne⟩ := Uex
  have hsub := hAll U hU hne
  obtain ⟨hu1,hu2⟩ := mem_filter.mp hU
  have hu := mem_powerset.mp hu1
  have ex : n - 3 ∈ U ↔ (n-3).Prime := by
    constructor
    · intro h
      exact (mem_filter.mp (hu h)).2.2.1
    intro h
    have ho : Odd (n-3) := Nat.odd_iff.mpr (by omega)
    have hr : n-3 ∈ R n :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, h, ho, by
        rw [show n - (n-3) = 3 by omega]; exact ⟨by decide, by decide⟩⟩
    apply hsub
    refine mem_filter.mpr ⟨hr,?_⟩
    change ((R n).filter (fun r => n - 3 < r)).card < 2
    have hh : (R n).filter (fun r => n - 3 < r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr'
      obtain ⟨hr1,hr2⟩ := mem_filter.mp hr'
      obtain ⟨_,_,_,_,hp,ho'⟩ := mem_filter.mp hr1
      have := hp.two_le
      rw [Nat.odd_iff] at ho'
      omega
    simp [hh]
  let v : ℕ := if (n-3).Prime then 1 else 0
  have hz : (∑ q ∈ U, bit 2 (n-q)) % 2 = v := by
    have col0 := hu2 0 (show 0 ∈ I n from mem_range.mpr (by omega))
    have col1 := hu2 1 (show 1 ∈ I n from mem_range.mpr hc)
    simp only [A,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three] at col0 col1
    have hs : (∑ q ∈ U, (bit 2 (n-q) + (bit 2 q + bit 3 q)) % 2) = v := by
      calc
        _ = ∑ q ∈ U, if q = n-3 then 1 else 0 := by
          apply sum_congr rfl
          intro q hq
          obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := mem_filter.mp (hu hq)
          rw [BX.residues bit (fun _ _ => rfl) n q hn hn24 (mem_range.mp h₁) h₂ h₃ h₄ h₅ h₆]
          simp only [show n - q = 3 ↔ q = n - 3 by omega]
        _ = v := by simp [sum_ite_eq',ex,v]
    have he := congrArg (fun a : ℕ => a % 2) hs
    simp only [← sum_nat_mod, sum_add_distrib] at he
    have vv : v < 2 := by unfold v;split <;> decide
    omega
  have par (X) (hX : X ∈ H n) : (∑ q ∈ tailRows n, Y n X q) % 2 = v := by
    obtain ⟨hi,he⟩ := mem_filter.mp hX
    have hX' := mem_powerset.mp hi
    rw [sum_subset hsub (f := Y n X) (fun q hq hq' =>
      he q (hu hq) (fun hl => hq' (mem_filter.mpr ⟨hu hq,hl⟩)))]
    have cz : (∑ q ∈ U, ∑ j ∈ X, A q j) % 2 = 0 := by
      rw [sum_comm, sum_nat_mod]
      simp only [sum_eq_zero (s := X) (fun j hj => hu2 j (hX' hj)), Nat.zero_mod]
    simp only [Y, ← sum_nat_mod, sum_add_distrib]
    omega
  refine ⟨BX.entropy (H n) (tailRows n) (Y n) htail hb.1
    (fun _ _ _ _ => Nat.mod_lt _ (by decide)) hb.2 v par, ?_⟩
  have hh : (H n).Nonempty := hb.1
  have hp : ((H n).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hh).ne'
  change (∑ X ∈ H n, (-1:ℝ)^(∑ q ∈ tailRows n, Y n X q)) / (H n).card = _
  have hsign (X) (hX : X ∈ H n) :
      (-1:ℝ)^(∑ q ∈ tailRows n, Y n X q) = if (n-3).Prime then -1 else 1 := by
    rw [neg_one_pow_eq_pow_mod_two, par X hX]
    unfold v
    split <;> norm_num
  rw [sum_congr rfl hsign, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hp]
