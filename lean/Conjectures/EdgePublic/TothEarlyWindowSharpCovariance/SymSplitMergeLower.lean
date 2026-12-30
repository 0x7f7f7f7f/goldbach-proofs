import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-!
# Split-Merge Mixing Lower Bound on `Sym(k)`

Proves `covK_lower_bound`: for large `k`, `0 ≤ s ≤ k^(1/5)`, `1/4 ≤ η ≤ 1`,
there exists a bounded Lipschitz test `g` (`bl g`) with `covK k s η g ≥ c_lo / (1 + s)^2`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeLower

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-! ## Section 1: Range of `ranksK` Equals Cycle Lengths Divided by `k` -/

private lemma exists_lenK_eq_of_ranksK_pos {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k))
    (i : ℕ) (hpos : 0 < ranksK k π i) :
    ∃ x : Fin k, ranksK k π i = (lenK k π x : ℝ) / (k : ℝ) := by
  unfold ranksK at hpos ⊢
  set S := (Finset.range (k + 1)).filter (fun j => (i : ℝ) < aboveK k π j)
  set j₀ := S.sup id
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hj0_pos : 0 < j₀ := by
    have : (0 : ℝ) < (j₀ : ℝ) := (div_pos_iff_of_pos_right hkpos).mp hpos
    exact_mod_cast this
  have hne : S.Nonempty := by
    by_contra hempty
    have h0 : j₀ = 0 := by simp [j₀, Finset.not_nonempty_iff_eq_empty.mp hempty]
    omega
  obtain ⟨j₁, hj₁S, hj₁eq⟩ := Finset.exists_mem_eq_sup S hne id
  have hj0_mem : j₀ ∈ S := by
    have : j₀ = j₁ := hj₁eq
    rw [this]; exact hj₁S
  have hj0_le : j₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1)
  have hj0_lt : (i : ℝ) < aboveK k π j₀ := (Finset.mem_filter.mp hj0_mem).2
  have hsucc_le : aboveK k π (j₀ + 1) ≤ (i : ℝ) := by
    by_cases hlt : j₀ + 1 ≤ k
    · by_contra hgt; push Not at hgt
      have hmem : j₀ + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hgt⟩
      have := Finset.le_sup (f := id) hmem
      change j₀ + 1 ≤ j₀ at this
      omega
    · have hzero : aboveK k π (j₀ + 1) = 0 := by
        rw [aboveK_eq_card_cyclesOf]
        have hempty : (cyclesOf π).filter (fun C => j₀ + 1 ≤ C.card) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro C hC
          rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
          rw [card_orbitOf]
          have := lenK_le k π x; omega
        rw [hempty]; simp
      rw [hzero]; exact Nat.cast_nonneg i
  have hdiff : aboveK k π (j₀ + 1) < aboveK k π j₀ := lt_of_le_of_lt hsucc_le hj0_lt
  rw [aboveK_eq_card_cyclesOf, aboveK_eq_card_cyclesOf, Nat.cast_lt] at hdiff
  have hex : ∃ C ∈ cyclesOf π, C.card = j₀ := by
    by_contra hno; push Not at hno
    have heq : (cyclesOf π).filter (fun C => j₀ ≤ C.card) =
        (cyclesOf π).filter (fun C => j₀ + 1 ≤ C.card) := by
      ext C; simp only [Finset.mem_filter, and_congr_right_iff]
      intro hC; have := hno C hC; omega
    rw [heq] at hdiff; exact lt_irrefl _ hdiff
  rcases hex with ⟨C, hC, hCcard⟩
  rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
  rw [card_orbitOf] at hCcard
  exact ⟨x, by rw [hCcard]⟩

private lemma exists_idx_ranksK_eq_lenK {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k) :
    ∃ i : ℕ, ranksK k π i = (lenK k π x : ℝ) / (k : ℝ) := by
  set ℓ := lenK k π x
  set i := ((cyclesOf π).filter (fun C => ℓ + 1 ≤ C.card)).card
  refine ⟨i, ?_⟩
  unfold ranksK
  congr 1; norm_cast
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hj_lt : (i : ℝ) < aboveK k π j := (Finset.mem_filter.mp hj).2
    rw [aboveK_eq_card_cyclesOf, Nat.cast_lt] at hj_lt
    change j ≤ ℓ
    by_contra hgt; push Not at hgt
    have hsub : (cyclesOf π).filter (fun C => j ≤ C.card) ⊆
        (cyclesOf π).filter (fun C => ℓ + 1 ≤ C.card) := by
      intro C hC; simp only [Finset.mem_filter] at hC ⊢
      exact ⟨hC.1, by omega⟩
    have := Finset.card_le_card hsub
    omega
  · have hmem : ℓ ∈ (Finset.range (k + 1)).filter (fun j => (i : ℝ) < aboveK k π j) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (lenK_le k π x), ?_⟩
      rw [aboveK_eq_card_cyclesOf, Nat.cast_lt]
      have hssub : (cyclesOf π).filter (fun C => ℓ + 1 ≤ C.card) ⊂
          (cyclesOf π).filter (fun C => ℓ ≤ C.card) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun C hC => by
          simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, by omega⟩, ?_⟩
        intro heq
        have h1 : orbitOf π x ∈ (cyclesOf π).filter (fun C => ℓ ≤ C.card) := by
          simp only [Finset.mem_filter]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), by rw [card_orbitOf]⟩
        rw [← heq, Finset.mem_filter, card_orbitOf] at h1
        omega
      exact Finset.card_lt_card hssub
    exact Finset.le_sup (f := id) hmem

/-! ## Section 2: Cycle Length Change Under a Transposition `π * Equiv.swap a b` -/

private lemma lenK_mul_swap_not_sameCycle {k : ℕ} (π : Equiv.Perm (Fin k)) {a b x : Fin k}
    (hxa : ¬ π.SameCycle x a) (hxb : ¬ π.SameCycle x b) :
    lenK k (π * Equiv.swap a b) x = lenK k π x := by
  have hiter : ∀ r : ℕ, ((π * Equiv.swap a b : Equiv.Perm (Fin k)) : Fin k → Fin k)^[r] x =
      (π : Fin k → Fin k)^[r] x := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change π (Equiv.swap a b ((π : Fin k → Fin k)^[r] x)) = _
      have hne_a : (π : Fin k → Fin k)^[r] x ≠ a := fun h =>
        hxa (sameCycle_iff_exists_nat_iterate.mpr ⟨r, h⟩)
      have hne_b : (π : Fin k → Fin k)^[r] x ≠ b := fun h =>
        hxb (sameCycle_iff_exists_nat_iterate.mpr ⟨r, h⟩)
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  apply lenK_eq_of_period (lenK_pos k π x)
  · rw [hiter, iterate_lenK]
  · intro j hj0 hjlt heq
    rw [hiter] at heq; have := lenK_minimal k π x hj0 heq; omega

private lemma lenK_mul_swap_merge {k : ℕ} (π : Equiv.Perm (Fin k)) {a b : Fin k}
    (hns : ¬ π.SameCycle a b) :
    ∀ x : Fin k, (π.SameCycle x a ∨ π.SameCycle x b) →
      lenK k (π * Equiv.swap a b) x = lenK k π a + lenK k π b := by
  set τ := π * Equiv.swap a b
  set ℓa := lenK k π a
  set ℓb := lenK k π b
  have hpart1 : ∀ r : ℕ, 1 ≤ r → r ≤ ℓb →
      (τ : Fin k → Fin k)^[r] a = (π : Fin k → Fin k)^[r] b := by
    intro r hr1 hrle
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · change π (Equiv.swap a b a) = π b; simp
      · rw [Function.iterate_succ_apply', ih hrpos (by omega)]
        change π (Equiv.swap a b ((π : Fin k → Fin k)^[r] b)) = _
        have hne_a : (π : Fin k → Fin k)^[r] b ≠ a := fun h =>
          hns (sameCycle_iff_exists_nat_iterate.mpr ⟨r, h⟩).symm
        have hne_b : (π : Fin k → Fin k)^[r] b ≠ b := fun h => by
          have := lenK_minimal k π b hrpos h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        exact (Function.iterate_succ_apply' (π : Fin k → Fin k) r b).symm
  have hpart2 : ∀ r : ℕ, 1 ≤ r → r ≤ ℓa →
      (τ : Fin k → Fin k)^[ℓb + r] a = (π : Fin k → Fin k)^[r] a := by
    intro r hr1 hrle
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rw [Function.iterate_succ_apply', hpart1 ℓb (lenK_pos k π b) le_rfl, iterate_lenK]
        change π (Equiv.swap a b b) = π a; simp
      · rw [show ℓb + (r + 1) = (ℓb + r) + 1 by omega, Function.iterate_succ_apply',
          ih hrpos (by omega)]
        change π (Equiv.swap a b ((π : Fin k → Fin k)^[r] a)) = _
        have hne_a : (π : Fin k → Fin k)^[r] a ≠ a := fun h => by
          have := lenK_minimal k π a hrpos h; omega
        have hne_b : (π : Fin k → Fin k)^[r] a ≠ b := fun h =>
          hns (sameCycle_iff_exists_nat_iterate.mpr ⟨r, h⟩)
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        exact (Function.iterate_succ_apply' (π : Fin k → Fin k) r a).symm
  have hlen_a : lenK k τ a = ℓa + ℓb := by
    rw [add_comm]
    apply lenK_eq_of_period (by have := lenK_pos k π a; omega)
    · rw [hpart2 ℓa (lenK_pos k π a) le_rfl, iterate_lenK]
    · intro j hj0 hjlt heq
      by_cases hjb : j ≤ ℓb
      · rw [hpart1 j hj0 hjb] at heq
        exact hns (sameCycle_iff_exists_nat_iterate.mpr ⟨j, heq⟩).symm
      · have hj' : 1 ≤ j - ℓb := by omega
        have hjeq : ℓb + (j - ℓb) = j := by omega
        rw [← hjeq, hpart2 (j - ℓb) hj' (by omega)] at heq
        have := lenK_minimal k π a hj' heq; omega
  intro x hx
  have hsc : τ.SameCycle a x := by
    rw [sameCycle_iff_exists_nat_iterate]
    rcases hx with hxa | hxb
    · obtain ⟨r, hrlt, rfl⟩ := sameCycle_iff_exists_lt_lenK.mp hxa.symm
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact ⟨0, rfl⟩
      · exact ⟨ℓb + r, hpart2 r hrpos (by omega)⟩
    · obtain ⟨r, hrlt, rfl⟩ := sameCycle_iff_exists_lt_lenK.mp hxb.symm
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact ⟨ℓb, by rw [hpart1 ℓb (lenK_pos k π b) le_rfl, iterate_lenK]; rfl⟩
      · exact ⟨r, hpart1 r hrpos (by omega)⟩
  rw [lenK_eq_of_sameCycle hsc, hlen_a]

private lemma lenK_mul_swap_split {k : ℕ} (π : Equiv.Perm (Fin k)) {a b : Fin k}
    (_hab : a ≠ b) {d : ℕ} (hd1 : 1 ≤ d) (hdlt : d < lenK k π a)
    (hdb : (π : Fin k → Fin k)^[d] a = b) :
    ∀ x : Fin k, π.SameCycle a x →
      lenK k (π * Equiv.swap a b) x = d ∨ lenK k (π * Equiv.swap a b) x = lenK k π a - d := by
  set τ := π * Equiv.swap a b
  set ℓ := lenK k π a
  have hp1 : ∀ r : ℕ, 1 ≤ r → r ≤ ℓ - d →
      (τ : Fin k → Fin k)^[r] a = (π : Fin k → Fin k)^[d + r] a := by
    intro r hr1 hrle
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · change π (Equiv.swap a b a) = (π : Fin k → Fin k)^[d + 1] a
        rw [Equiv.swap_apply_left, ← hdb, Function.iterate_succ_apply']
      · rw [Function.iterate_succ_apply', ih hrpos (by omega)]
        change π (Equiv.swap a b ((π : Fin k → Fin k)^[d + r] a)) = _
        have hne_a : (π : Fin k → Fin k)^[d + r] a ≠ a := fun h => by
          have := lenK_minimal k π a (by omega) h; omega
        have hne_b : (π : Fin k → Fin k)^[d + r] a ≠ b := fun h => by
          rw [← hdb, Function.iterate_add_apply] at h
          have hper : (π : Fin k → Fin k)^[r] a = a := π.injective.iterate d h
          have := lenK_minimal k π a hrpos hper; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, show d + (r + 1) = (d + r) + 1 by omega]
        exact (Function.iterate_succ_apply' (π : Fin k → Fin k) (d + r) a).symm
  have hp2 : ∀ r : ℕ, 1 ≤ r → r ≤ d →
      (τ : Fin k → Fin k)^[r] b = (π : Fin k → Fin k)^[r] a := by
    intro r hr1 hrle
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · change π (Equiv.swap a b b) = π a; simp
      · rw [Function.iterate_succ_apply', ih hrpos (by omega)]
        change π (Equiv.swap a b ((π : Fin k → Fin k)^[r] a)) = _
        have hne_a : (π : Fin k → Fin k)^[r] a ≠ a := fun h => by
          have := lenK_minimal k π a hrpos h; omega
        have hne_b : (π : Fin k → Fin k)^[r] a ≠ b := fun h => by
          rw [← hdb] at h
          have hper : (π : Fin k → Fin k)^[d - r] a = a := by
            apply π.injective.iterate r
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]; exact h.symm
          have := lenK_minimal k π a (by omega) hper; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        exact (Function.iterate_succ_apply' (π : Fin k → Fin k) r a).symm
  have hlen_a : lenK k τ a = ℓ - d := by
    apply lenK_eq_of_period (by omega)
    · rw [hp1 (ℓ - d) (by omega) le_rfl, Nat.add_sub_of_le (by omega), iterate_lenK]
    · intro j hj0 hjlt heq
      rw [hp1 j hj0 (by omega)] at heq
      have := lenK_minimal k π a (by omega) heq; omega
  have hlen_b : lenK k τ b = d := by
    apply lenK_eq_of_period hd1
    · rw [hp2 d hd1 le_rfl, hdb]
    · intro j hj0 hjlt heq
      rw [hp2 j hj0 (by omega), ← hdb] at heq
      have hper : (π : Fin k → Fin k)^[d - j] a = a := by
        apply π.injective.iterate j
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]; exact heq.symm
      have := lenK_minimal k π a (by omega) hper; omega
  intro x hax
  obtain ⟨r, hrlt, rfl⟩ := sameCycle_iff_exists_lt_lenK.mp hax
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · right; simpa using hlen_a
  · by_cases hrd : r ≤ d
    · left
      have hsc : τ.SameCycle b ((π : Fin k → Fin k)^[r] a) :=
        sameCycle_iff_exists_nat_iterate.mpr ⟨r, hp2 r hrpos hrd⟩
      rw [lenK_eq_of_sameCycle hsc, hlen_b]
    · right
      have hsc : τ.SameCycle a ((π : Fin k → Fin k)^[r] a) :=
        sameCycle_iff_exists_nat_iterate.mpr
          ⟨r - d, by rw [hp1 (r - d) (by omega) (by omega), Nat.add_sub_of_le (by omega)]⟩
      rw [lenK_eq_of_sameCycle hsc, hlen_a]

/-! ## Section 3: Test Function `g`, Bounded-Lipschitz, Variance, and Dirichlet Form -/

private noncomputable def tent (s₀ p : ℝ) : ℝ :=
  max 0 (1 / (2 * s₀) - |p - 5 / (2 * s₀)|)

private noncomputable def testG (s₀ η : ℝ) (x : ℕ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i : ℕ, r = max 0 (η / (2 * s₀) - |x i - 5 * η / (2 * s₀)|)}

private lemma tent_nonneg (s₀ p : ℝ) : 0 ≤ tent s₀ p := le_max_left _ _

private lemma tent_le (s₀ p : ℝ) (hs₀ : 0 < s₀) : tent s₀ p ≤ 1 / (2 * s₀) := by
  unfold tent
  exact max_le (by positivity) (by linarith [abs_nonneg (p - 5 / (2 * s₀))])

private lemma tent_eq_zero_of_ge {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 3 / s₀ ≤ p) :
    tent s₀ p = 0 := by
  unfold tent
  apply max_eq_left
  have h1 : 1 / (2 * s₀) ≤ p - 5 / (2 * s₀) := by
    have : 5 / (2 * s₀) + 1 / (2 * s₀) = 3 / s₀ := by field_simp [ne_of_gt hs₀]; ring
    linarith
  have h2 : p - 5 / (2 * s₀) ≤ |p - 5 / (2 * s₀)| := le_abs_self _
  linarith

private lemma tent_eq_zero_of_le {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : p ≤ 2 / s₀) :
    tent s₀ p = 0 := by
  unfold tent
  apply max_eq_left
  have h1 : 1 / (2 * s₀) ≤ -(p - 5 / (2 * s₀)) := by
    have : 5 / (2 * s₀) - 1 / (2 * s₀) = 2 / s₀ := by field_simp [ne_of_gt hs₀]; ring
    linarith
  have h2 : -(p - 5 / (2 * s₀)) ≤ |p - 5 / (2 * s₀)| := neg_le_abs _
  linarith

private lemma tent_ge_quarter {s₀ p : ℝ} (hs₀ : 0 < s₀)
    (h1 : 9 / (4 * s₀) ≤ p) (h2 : p ≤ 11 / (4 * s₀)) :
    1 / (4 * s₀) ≤ tent s₀ p := by
  unfold tent
  refine le_max_of_le_right ?_
  have habs : |p - 5 / (2 * s₀)| ≤ 1 / (4 * s₀) := by
    rw [abs_le]
    have ha : 5 / (2 * s₀) - 1 / (4 * s₀) = 9 / (4 * s₀) := by field_simp [ne_of_gt hs₀]; ring
    have hb : 5 / (2 * s₀) + 1 / (4 * s₀) = 11 / (4 * s₀) := by field_simp [ne_of_gt hs₀]; ring
    constructor <;> linarith
  have hc : 1 / (2 * s₀) - 1 / (4 * s₀) = 1 / (4 * s₀) := by field_simp [ne_of_gt hs₀]; ring
  linarith

private lemma testG_bl {s₀ η : ℝ} (hs₀ : 4 ≤ s₀) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    bl (testG s₀ η) := by
  have hspos : 0 < s₀ := by linarith
  have hbdd : ∀ x : ℕ → ℝ, BddAbove
      {r : ℝ | ∃ i : ℕ, r = max 0 (η / (2 * s₀) - |x i - 5 * η / (2 * s₀)|)} := by
    intro x; refine ⟨η / (2 * s₀), ?_⟩
    rintro r ⟨i, rfl⟩
    exact max_le (by positivity) (by linarith [abs_nonneg (x i - 5 * η / (2 * s₀))])
  have hne : ∀ x : ℕ → ℝ,
      {r : ℝ | ∃ i : ℕ, r = max 0 (η / (2 * s₀) - |x i - 5 * η / (2 * s₀)|)}.Nonempty :=
    fun x => ⟨_, ⟨0, rfl⟩⟩
  constructor
  · intro x
    have h0 : 0 ≤ testG s₀ η x :=
      le_csSup (hbdd x) ⟨0, rfl⟩ |>.trans' (le_max_left _ _)
    have hle : testG s₀ η x ≤ 1 := by
      refine csSup_le (hne x) ?_
      rintro r ⟨i, rfl⟩
      refine max_le (by norm_num) ?_
      have hfrac : η / (2 * s₀) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith [abs_nonneg (x i - 5 * η / (2 * s₀))]
    rw [abs_of_nonneg h0]; exact hle
  · intro x y a hxy
    have ha : 0 ≤ a := (abs_nonneg _).trans (hxy 0)
    have hside : ∀ u v : ℕ → ℝ, (∀ i, |u i - v i| ≤ a) → testG s₀ η u ≤ testG s₀ η v + a := by
      intro u v huv
      refine csSup_le (hne u) ?_
      rintro r ⟨i, rfl⟩
      have hvi : max 0 (η / (2 * s₀) - |v i - 5 * η / (2 * s₀)|) ≤ testG s₀ η v :=
        le_csSup (hbdd v) ⟨i, rfl⟩
      have htri : |v i - 5 * η / (2 * s₀)| ≤ |u i - 5 * η / (2 * s₀)| + a := by
        have h1 : v i - 5 * η / (2 * s₀) = (u i - 5 * η / (2 * s₀)) - (u i - v i) := by ring
        rw [h1]
        exact (abs_sub _ _).trans (by linarith [huv i])
      refine max_le (by linarith [le_max_left 0 (η / (2 * s₀) - |v i - 5 * η / (2 * s₀)|)]) ?_
      have h2 := le_max_right 0 (η / (2 * s₀) - |v i - 5 * η / (2 * s₀)|)
      linarith
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hside x y hxy],
           by linarith [hside y x (fun i => by rw [abs_sub_comm]; exact hxy i)]⟩

private noncomputable def h1Fn (k : ℕ) (s₀ : ℝ) (π : Equiv.Perm (Fin k)) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun x : Fin k => tent s₀ ((lenK k π x : ℝ) / (k : ℝ)))
  else 0

private lemma le_h1Fn {k : ℕ} (hk : 1 ≤ k) (s₀ : ℝ) (π : Equiv.Perm (Fin k)) (x : Fin k) :
    tent s₀ ((lenK k π x : ℝ) / (k : ℝ)) ≤ h1Fn k s₀ π := by
  have hk0 : 0 < k := by omega
  simp only [h1Fn, hk0, ↓reduceDIte]
  exact Finset.le_sup' (fun y : Fin k => tent s₀ ((lenK k π y : ℝ) / (k : ℝ))) (Finset.mem_univ x)

private lemma h1Fn_le {k : ℕ} (hk : 1 ≤ k) {s₀ c : ℝ} (π : Equiv.Perm (Fin k))
    (h : ∀ x : Fin k, tent s₀ ((lenK k π x : ℝ) / (k : ℝ)) ≤ c) :
    h1Fn k s₀ π ≤ c := by
  have hk0 : 0 < k := by omega
  simp only [h1Fn, hk0, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun x _ => h x

private lemma h1Fn_nonneg {k : ℕ} (hk : 1 ≤ k) (s₀ : ℝ) (π : Equiv.Perm (Fin k)) :
    0 ≤ h1Fn k s₀ π :=
  (tent_nonneg s₀ _).trans (le_h1Fn hk s₀ π ⟨0, hk⟩)

private lemma testG_ranksK_eq {k : ℕ} (hk : 1 ≤ k) {s₀ η : ℝ} (hs₀ : 4 ≤ s₀) (hη : 0 < η)
    (π : Equiv.Perm (Fin k)) :
    testG s₀ η (fun i => η * ranksK k π i) = η * h1Fn k s₀ π := by
  have hspos : 0 < s₀ := by linarith
  have hk0 : 0 < k := by omega
  have hscale : ∀ p : ℝ, max 0 (η / (2 * s₀) - |η * p - 5 * η / (2 * s₀)|) = η * tent s₀ p := by
    intro p; unfold tent
    rw [mul_max_of_nonneg _ _ (le_of_lt hη), mul_zero]
    congr 1
    have h1 : η * p - 5 * η / (2 * s₀) = η * (p - 5 / (2 * s₀)) := by ring
    rw [h1, abs_mul, abs_of_pos hη]
    ring
  unfold testG
  simp_rw [hscale]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro r ⟨i, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
    rcases eq_or_lt_of_le (ranksK_nonneg k π i) with h0 | hpos
    · rw [← h0, tent_eq_zero_of_le hspos (by positivity)]
      exact h1Fn_nonneg hk s₀ π
    · obtain ⟨x, hx⟩ := exists_lenK_eq_of_ranksK_pos hk π i hpos
      rw [hx]
      exact le_h1Fn hk s₀ π x
  · have hbdd : BddAbove {r : ℝ | ∃ i : ℕ, r = η * tent s₀ (ranksK k π i)} := by
      refine ⟨η * (1 / (2 * s₀)), ?_⟩
      rintro r ⟨i, rfl⟩
      exact mul_le_mul_of_nonneg_left (tent_le s₀ _ hspos) (le_of_lt hη)
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩)
      (fun x : Fin k => tent s₀ ((lenK k π x : ℝ) / (k : ℝ)))
    simp only [h1Fn, hk0, ↓reduceDIte, hx₀]
    obtain ⟨i, hi⟩ := exists_idx_ranksK_eq_lenK π x₀
    exact le_csSup hbdd ⟨i, by rw [hi]⟩

private lemma prob_h1Fn_eq_zero_ge {k : ℕ} {s₀ : ℝ} (hs₀ : 4 ≤ s₀) (hks : 256 * s₀ ≤ (k : ℝ)) :
    1 / 3 ≤ unifK k (fun π => if h1Fn k s₀ π = 0 then (1 : ℝ) else 0) := by
  have hspos : 0 < s₀ := by linarith
  have hkpos_r : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  let Isup : Finset ℕ := (Finset.Icc 1 k).filter
    (fun ℓ => 2 * (k : ℝ) / s₀ < (ℓ : ℝ) ∧ (ℓ : ℝ) < 3 * (k : ℝ) / s₀)
  let Nsup : Equiv.Perm (Fin k) → ℝ := fun π =>
    ∑ ℓ ∈ Isup, (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ)
  have hE_Nsup : unifK k Nsup ≤ 2 / 3 := by
    have h1 : unifK k Nsup = ∑ ℓ ∈ Isup, (1 / (ℓ : ℝ)) := by
      simp only [Nsup, unifK_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
      exact exp_count_cycles_of_len k hm.1 hm.2
    rw [h1]
    have hcard : (Isup.card : ℝ) ≤ (k : ℝ) / s₀ + 1 := by
      let a := Nat.floor (2 * (k : ℝ) / s₀)
      let b := Nat.floor (3 * (k : ℝ) / s₀)
      have hsub : Isup ⊆ Finset.Icc (a + 1) b := by
        intro ℓ hℓ
        rcases (Finset.mem_filter.mp hℓ).2 with ⟨hlo, hhi⟩
        rw [Finset.mem_Icc]
        refine ⟨Nat.succ_le_of_lt (Nat.floor_lt (by positivity) |>.mpr hlo),
                Nat.le_floor (le_of_lt hhi)⟩
      have hc : Isup.card ≤ b + 1 - (a + 1) := by
        have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
      have hab : a ≤ b := Nat.floor_mono (by
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hspos))
      have ha_gt : 2 * (k : ℝ) / s₀ - 1 < (a : ℝ) := by linarith [Nat.lt_floor_add_one (2 * (k : ℝ) / s₀)]
      have hb_le : (b : ℝ) ≤ 3 * (k : ℝ) / s₀ := Nat.floor_le (by positivity)
      have hcast : (Isup.card : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have hc' : Isup.card ≤ b - a := by omega
        have := Nat.cast_le (α := ℝ).mpr hc'
        rwa [Nat.cast_sub hab] at this
      have hdiff : 3 * (k : ℝ) / s₀ - 2 * (k : ℝ) / s₀ = (k : ℝ) / s₀ := by ring
      linarith
    have hterm : ∀ ℓ ∈ Isup, 1 / (ℓ : ℝ) ≤ s₀ / (2 * (k : ℝ)) := by
      intro ℓ hℓ
      have hlo := (Finset.mem_filter.mp hℓ).2.1
      rw [div_le_div_iff₀ (by linarith [show (0 : ℝ) < 2 * (k : ℝ) / s₀ by positivity]) (by positivity)]
      have : 2 * (k : ℝ) < (ℓ : ℝ) * s₀ := (div_lt_iff₀ hspos).mp hlo
      linarith
    calc ∑ ℓ ∈ Isup, (1 / (ℓ : ℝ))
        ≤ ∑ _ℓ ∈ Isup, (s₀ / (2 * (k : ℝ))) := Finset.sum_le_sum hterm
      _ = (Isup.card : ℝ) * (s₀ / (2 * (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) / s₀ + 1) * (s₀ / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / 2 + s₀ / (2 * (k : ℝ)) := by field_simp [ne_of_gt hspos, ne_of_gt hkpos_r]
      _ ≤ 2 / 3 := by
          have : s₀ / (2 * (k : ℝ)) ≤ 1 / 512 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
  have hpt : ∀ π : Equiv.Perm (Fin k),
      1 - Nsup π ≤ if h1Fn k s₀ π = 0 then (1 : ℝ) else 0 := by
    intro π
    by_cases h0 : h1Fn k s₀ π = 0
    · simp only [h0, ↓reduceIte]
      have hnn : 0 ≤ Nsup π := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    · simp only [h0, ↓reduceIte]
      have hex : ∃ x : Fin k, 0 < tent s₀ ((lenK k π x : ℝ) / (k : ℝ)) := by
        by_contra hall; push Not at hall
        apply h0; apply le_antisymm
        · exact h1Fn_le hk1 π hall
        · exact h1Fn_nonneg hk1 s₀ π
      rcases hex with ⟨x, hxpos⟩
      have hlo : 2 / s₀ < (lenK k π x : ℝ) / (k : ℝ) := by
        by_contra hle; push Not at hle
        rw [tent_eq_zero_of_le hspos hle] at hxpos; exact lt_irrefl 0 hxpos
      have hhi : (lenK k π x : ℝ) / (k : ℝ) < 3 / s₀ := by
        by_contra hge; push Not at hge
        rw [tent_eq_zero_of_ge hspos hge] at hxpos; exact lt_irrefl 0 hxpos
      have hmem : lenK k π x ∈ Isup := by
        simp only [Isup, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨lenK_pos k π x, lenK_le k π x⟩, ?_, ?_⟩
        · have := (div_lt_div_iff₀ hspos hkpos_r).mp hlo
          rw [div_lt_iff₀ hspos]; linarith
        · have := (div_lt_div_iff₀ hkpos_r hspos).mp hhi
          rw [lt_div_iff₀ hspos]; linarith
      have hN1_nat : 1 ≤ ∑ ℓ ∈ Isup, ((cyclesOf π).filter (fun C => C.card = ℓ)).card :=
        le_trans (Finset.card_pos.mpr ⟨orbitOf π x,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), card_orbitOf π x⟩⟩)
          (Finset.single_le_sum (f := fun ℓ => ((cyclesOf π).filter (fun C => C.card = ℓ)).card)
            (fun _ _ => Nat.zero_le _) hmem)
      have hN1 : (1 : ℝ) ≤ Nsup π := by
        dsimp only [Nsup]; rw [← Nat.cast_sum]; exact_mod_cast hN1_nat
      linarith
  calc (1 / 3 : ℝ) ≤ 1 - unifK k Nsup := by linarith
    _ = unifK k (fun π => 1 - Nsup π) := by rw [unifK_sub, unifK_const]
    _ ≤ unifK k (fun π => if h1Fn k s₀ π = 0 then (1 : ℝ) else 0) := unifK_mono hpt

private lemma prob_h1Fn_ge_quarter_ge {k : ℕ} {s₀ : ℝ} (hs₀ : 4 ≤ s₀) (hks : 256 * s₀ ≤ (k : ℝ)) :
    1 / 7 ≤ unifK k (fun π => if 1 / (4 * s₀) ≤ h1Fn k s₀ π then (1 : ℝ) else 0) := by
  have hspos : 0 < s₀ := by linarith
  have hkpos_r : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  let Icore : Finset ℕ := (Finset.Icc 1 k).filter
    (fun ℓ => 9 * (k : ℝ) / (4 * s₀) ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 11 * (k : ℝ) / (4 * s₀))
  let Ncore : Equiv.Perm (Fin k) → ℝ := fun π =>
    ∑ ℓ ∈ Icore, (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ)
  have hE_Ncore_eq : unifK k Ncore = ∑ ℓ ∈ Icore, (1 / (ℓ : ℝ)) := by
    simp only [Ncore, unifK_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
    exact exp_count_cycles_of_len k hm.1 hm.2
  have hE_Ncore_ge : 1 / 6 ≤ unifK k Ncore := by
    rw [hE_Ncore_eq]
    let L₁ := Nat.ceil (9 * (k : ℝ) / (4 * s₀))
    let L₂ := Nat.floor (11 * (k : ℝ) / (4 * s₀))
    have hL₁_ge1 : 1 ≤ L₁ := by
      have h1 : (1 : ℝ) ≤ 9 * (k : ℝ) / (4 * s₀) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : (1 : ℝ) ≤ (L₁ : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hL₂_lek : L₂ ≤ k := by
      have : 11 * (k : ℝ) / (4 * s₀) ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      exact Nat.floor_le_of_le this
    have hsub : Finset.Icc L₁ L₂ ⊆ Icore := by
      intro ℓ hℓ
      rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
      simp only [Icore, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hL₁_ge1.trans h1, h2.trans hL₂_lek⟩,
        (Nat.le_ceil _).trans (Nat.cast_le.mpr h1),
        (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))⟩
    have hcard_ge : (k : ℝ) / (2 * s₀) - 1 ≤ (Icore.card : ℝ) := by
      have h1 : (Finset.Icc L₁ L₂).card ≤ Icore.card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have hL₁_lt : (L₁ : ℝ) < 9 * (k : ℝ) / (4 * s₀) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hL₂_gt : 11 * (k : ℝ) / (4 * s₀) - 1 < (L₂ : ℝ) := by
        linarith [Nat.lt_floor_add_one (11 * (k : ℝ) / (4 * s₀))]
      have hL12 : L₁ ≤ L₂ + 1 := by
        have : (L₁ : ℝ) < (L₂ : ℝ) + 1 := by
          have hsub : 11 * (k : ℝ) / (4 * s₀) - 9 * (k : ℝ) / (4 * s₀) =
              2 * (k : ℝ) / (4 * s₀) := by ring
          have : 2 * (k : ℝ) / (4 * s₀) ≥ 128 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
          linarith
        exact_mod_cast le_of_lt this
      have hc : ((L₂ + 1 : ℕ) : ℝ) - (L₁ : ℝ) ≤ (Icore.card : ℝ) := by
        rw [← Nat.cast_sub hL12]; exact_mod_cast h1
      push_cast at hc
      have hdiff : 11 * (k : ℝ) / (4 * s₀) - 9 * (k : ℝ) / (4 * s₀) = (k : ℝ) / (2 * s₀) := by
        field_simp [ne_of_gt hspos]; ring
      linarith
    have hterm : ∀ ℓ ∈ Icore, 4 * s₀ / (11 * (k : ℝ)) ≤ 1 / (ℓ : ℝ) := by
      intro ℓ hℓ
      have hhi := (Finset.mem_filter.mp hℓ).2.2
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
      rw [div_le_div_iff₀ (by positivity) hℓpos]
      have : (ℓ : ℝ) * (4 * s₀) ≤ 11 * (k : ℝ) := (le_div_iff₀ (by positivity)).mp hhi
      linarith
    calc (1 / 6 : ℝ) ≤ ((k : ℝ) / (2 * s₀) - 1) * (4 * s₀ / (11 * (k : ℝ))) := by
          have hs : ((k : ℝ) / (2 * s₀) - 1) * (4 * s₀ / (11 * (k : ℝ))) =
              2 / 11 - 4 * s₀ / (11 * (k : ℝ)) := by
            field_simp [ne_of_gt hspos, ne_of_gt hkpos_r]; ring
          rw [hs]
          have : 4 * s₀ / (11 * (k : ℝ)) ≤ 1 / 704 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
      _ ≤ (Icore.card : ℝ) * (4 * s₀ / (11 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _ℓ ∈ Icore, (4 * s₀ / (11 * (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ Icore, (1 / (ℓ : ℝ)) := Finset.sum_le_sum hterm
  have hE_Ncore_sq : unifK k (fun π => (Ncore π) ^ 2) ≤
      unifK k Ncore + (unifK k Ncore) ^ 2 := by
    have hpt : ∀ π : Equiv.Perm (Fin k),
        (Ncore π) ^ 2 = Ncore π +
          ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore,
            ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
              if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0 := by
      intro π
      have hN_eq : Ncore π = (((cyclesOf π).filter (fun C => C.card ∈ Icore)).card : ℝ) := by
        unfold Ncore
        rw [← Nat.cast_sum]
        congr 1
        symm
        exact Finset.card_eq_sum_card_fiberwise (f := Finset.card)
          (fun C hC => (Finset.mem_filter.mp hC).2) |>.trans (Finset.sum_congr rfl fun ℓ _ =>
            congrArg Finset.card (by ext C; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ ‹_›⟩, h2⟩⟩))
      set S := (cyclesOf π).filter (fun C => C.card ∈ Icore)
      have hpair : ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore,
          ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
          (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have hswap : ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore,
            ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
              (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
            ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
              ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore,
                (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) := by
          trans (∑ ℓ₁ ∈ Icore, ∑ C₁ ∈ cyclesOf π, ∑ ℓ₂ ∈ Icore, ∑ C₂ ∈ (cyclesOf π).erase C₁,
              if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun C₁ _ => ?_
            trans (∑ ℓ₁ ∈ Icore, ∑ C₂ ∈ (cyclesOf π).erase C₁, ∑ ℓ₂ ∈ Icore,
                if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ C₁ ∈ cyclesOf π, ∀ C₂ ∈ (cyclesOf π).erase C₁,
            ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore, (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
            if C₁ ∈ S ∧ C₂ ∈ S then (1 : ℝ) else 0 := by
          intro C₁ hC₁ C₂ hC₂
          have hC₂m := Finset.mem_of_mem_erase hC₂
          have hprod : ∀ ℓ₁ ℓ₂, (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
              (if C₁.card = ℓ₁ then (1 : ℝ) else 0) * (if C₂.card = ℓ₂ then (1 : ℝ) else 0) :=
            fun ℓ₁ ℓ₂ => by by_cases h1 : C₁.card = ℓ₁ <;> by_cases h2 : C₂.card = ℓ₂ <;> simp [h1, h2]
          simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq, S,
            Finset.mem_filter, hC₁, hC₂m, true_and]
          by_cases h1 : C₁.card ∈ Icore <;> by_cases h2 : C₂.card ∈ Icore <;> simp [h1, h2]
        have hsum1 : ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
            ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore, (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
            ∑ C₁ ∈ S, ∑ C₂ ∈ S.erase C₁, (1 : ℝ) := by
          rw [Finset.sum_congr rfl fun C₁ hC₁ => Finset.sum_congr rfl fun C₂ hC₂ => hinner C₁ hC₁ C₂ hC₂]
          have hsubS : S ⊆ cyclesOf π := Finset.filter_subset _ _
          rw [← Finset.sum_subset hsubS (fun C₁ _ hnot =>
            Finset.sum_eq_zero fun C₂ _ => by simp [hnot])]
          refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
          have hsubE : S.erase C₁ ⊆ (cyclesOf π).erase C₁ := Finset.erase_subset_erase C₁ hsubS
          rw [← Finset.sum_subset hsubE (fun C₂ hC₂ hnot => by
            have hC₂not : C₂ ∉ S := fun h => hnot (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hC₂, h⟩)
            simp [hC₂not])]
          exact Finset.sum_congr rfl fun C₂ hC₂ => by simp [hC₁, Finset.mem_of_mem_erase hC₂]
        rw [hsum1]
        have hcnt : ∀ C₁ ∈ S, ∑ _C₂ ∈ S.erase C₁, (1 : ℝ) = (S.card : ℝ) - 1 := by
          intro C₁ hC₁
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hC₁,
            Nat.cast_sub (Finset.card_pos.mpr ⟨C₁, hC₁⟩), Nat.cast_one]
        rw [Finset.sum_congr rfl hcnt, Finset.sum_const, nsmul_eq_mul]
      rw [hpair, hN_eq]; ring
    simp_rw [hpt, unifK_add, unifK_sum]
    have hpair_le : ∑ ℓ₁ ∈ Icore, ∑ ℓ₂ ∈ Icore, unifK k (fun π =>
        ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) ≤ (unifK k Ncore) ^ 2 := by
      rw [hE_Ncore_eq, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ₁ hℓ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ₂ hℓ₂ => ?_
      have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ₁).1
      have hm2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ₂).1
      rw [exp_count_distinct_cycle_pairs k hm1.1 hm2.1]
      split_ifs
      · apply le_of_eq; ring
      · positivity
    linarith
  let ind : Equiv.Perm (Fin k) → ℝ := fun π => if 1 / (4 * s₀) ≤ h1Fn k s₀ π then 1 else 0
  have hN_eq_mul : ∀ π, Ncore π = Ncore π * ind π := by
    intro π
    by_cases hpos : 0 < Ncore π
    · have hex : ∃ ℓ ∈ Icore, 0 < ((cyclesOf π).filter (fun C => C.card = ℓ)).card := by
        by_contra hall; push Not at hall
        have h0 : Ncore π = 0 := Finset.sum_eq_zero fun ℓ hℓ => by
          have := Nat.eq_zero_of_le_zero (hall ℓ hℓ); simp [this]
        linarith
      rcases hex with ⟨ℓ, hℓI, hcardpos⟩
      rcases Finset.card_pos.mp hcardpos with ⟨C, hC⟩
      rcases Finset.mem_filter.mp hC with ⟨hCcyc, hCcard⟩
      rcases Finset.mem_image.mp hCcyc with ⟨x, _, rfl⟩
      rw [card_orbitOf] at hCcard
      rcases (Finset.mem_filter.mp hℓI).2 with ⟨hlo, hhi⟩
      have h1 : 9 / (4 * s₀) ≤ (lenK k π x : ℝ) / (k : ℝ) := by
        rw [hCcard, le_div_iff₀ hkpos_r]
        have := (div_le_iff₀ (by positivity)).mp hlo
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have h2 : (lenK k π x : ℝ) / (k : ℝ) ≤ 11 / (4 * s₀) := by
        rw [hCcard, div_le_iff₀ hkpos_r]
        have := (le_div_iff₀ (by positivity)).mp hhi
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      have hge : 1 / (4 * s₀) ≤ h1Fn k s₀ π :=
        (tent_ge_quarter hspos h1 h2).trans (le_h1Fn hk1 s₀ π x)
      simp only [ind, hge, ↓reduceIte, mul_one]
    · have h0 : Ncore π = 0 := le_antisymm (not_lt.mp hpos)
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      rw [h0, zero_mul]
  have hcs : (unifK k Ncore) ^ 2 ≤ unifK k (fun π => (Ncore π) ^ 2) * unifK k ind := by
    have hrewrite : unifK k Ncore = unifK k (fun π => Ncore π * ind π) := by
      congr 1; ext π; exact hN_eq_mul π
    rw [hrewrite]
    unfold unifK
    rw [mul_pow]
    have hsum_cs : (∑ π : Equiv.Perm (Fin k), Ncore π * ind π) ^ 2 ≤
        (∑ π : Equiv.Perm (Fin k), (Ncore π) ^ 2) * (∑ π : Equiv.Perm (Fin k), (ind π) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Ncore ind
    have hind_sq : ∀ π, (ind π) ^ 2 = ind π := fun π => by
      dsimp [ind]; split_ifs <;> norm_num
    simp_rw [hind_sq] at hsum_cs
    calc (1 / (k.factorial : ℝ)) ^ 2 * (∑ π : Equiv.Perm (Fin k), Ncore π * ind π) ^ 2
        ≤ (1 / (k.factorial : ℝ)) ^ 2 *
            ((∑ π : Equiv.Perm (Fin k), (Ncore π) ^ 2) * (∑ π : Equiv.Perm (Fin k), ind π)) :=
          mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg _)
      _ = _ := by ring
  have hEpos : 0 < unifK k Ncore := by linarith
  have hcomb : (unifK k Ncore) ^ 2 ≤ (unifK k Ncore + (unifK k Ncore) ^ 2) * unifK k ind :=
    hcs.trans (mul_le_mul_of_nonneg_right hE_Ncore_sq
      (unifK_nonneg fun π => by dsimp [ind]; split_ifs <;> norm_num))
  have hdiv : unifK k Ncore / (1 + unifK k Ncore) ≤ unifK k ind := by
    rw [div_le_iff₀ (by linarith)]
    have hfactor : unifK k Ncore * (1 + unifK k Ncore) =
        unifK k Ncore + (unifK k Ncore) ^ 2 := by ring
    nlinarith
  have hmono : (1 / 7 : ℝ) ≤ unifK k Ncore / (1 + unifK k Ncore) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  exact hmono.trans hdiv

private lemma var_h1Fn_ge {k : ℕ} {s₀ : ℝ} (hs₀ : 4 ≤ s₀) (hks : 256 * s₀ ≤ (k : ℝ)) :
    1 / (448 * s₀ ^ 2) ≤
      unifK k (fun π => (h1Fn k s₀ π - unifK k (h1Fn k s₀)) ^ 2) := by
  have hspos : 0 < s₀ := by linarith
  have hP0 := prob_h1Fn_eq_zero_ge hs₀ hks
  have hP1 := prob_h1Fn_ge_quarter_ge hs₀ hks
  set μ := unifK k (h1Fn k s₀)
  set a := 1 / (4 * s₀)
  have ha_pos : 0 < a := by positivity
  by_cases hμ : a / 2 ≤ μ
  · have hpt : ∀ π, (a / 2) ^ 2 * (if h1Fn k s₀ π = 0 then (1 : ℝ) else 0) ≤
        (h1Fn k s₀ π - μ) ^ 2 := by
      intro π; split_ifs with h0
      · rw [h0, zero_sub, neg_sq, mul_one]; nlinarith
      · rw [mul_zero]; exact sq_nonneg _
    have hvar := unifK_mono hpt
    rw [unifK_smul] at hvar
    have h1 : (1 / 3 : ℝ) * (a / 2) ^ 2 ≤ unifK k (fun π => (h1Fn k s₀ π - μ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hP0 (sq_nonneg (a / 2)); linarith
    have h2 : 1 / (448 * s₀ ^ 2) ≤ (1 / 3 : ℝ) * (a / 2) ^ 2 := by
      dsimp [a]; rw [div_pow, div_pow]; field_simp [ne_of_gt hspos]; norm_num
    exact h2.trans h1
  · push Not at hμ
    have hpt : ∀ π, (a / 2) ^ 2 * (if a ≤ h1Fn k s₀ π then (1 : ℝ) else 0) ≤
        (h1Fn k s₀ π - μ) ^ 2 := by
      intro π; split_ifs with hge
      · rw [mul_one]; nlinarith
      · rw [mul_zero]; exact sq_nonneg _
    have hvar := unifK_mono hpt
    rw [unifK_smul] at hvar
    have h1 : (1 / 7 : ℝ) * (a / 2) ^ 2 ≤ unifK k (fun π => (h1Fn k s₀ π - μ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hP1 (sq_nonneg (a / 2)); linarith
    have h2 : 1 / (448 * s₀ ^ 2) ≤ (1 / 7 : ℝ) * (a / 2) ^ 2 := by
      dsimp [a]; rw [div_pow, div_pow]; field_simp [ne_of_gt hspos]; norm_num
    exact h2.trans h1

private lemma dirichlet_h1Fn_le {k : ℕ} {s₀ : ℝ} (hs₀ : 4 ≤ s₀) (hks : 256 * s₀ ≤ (k : ℝ)) :
    unifK k (fun π => h1Fn k s₀ π * (h1Fn k s₀ π - K_op k (h1Fn k s₀) π)) ≤
      3 / (2 * s₀ ^ 3) := by
  have hspos : 0 < s₀ := by linarith
  have hkpos_r : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  classical
  rw [dirichlet_eq_half_sq_avg hk1]
  set T : ℝ := 3 * (k : ℝ) / s₀
  -- If h1Fn(π) ≠ h1Fn(π * swap a b), then either lenK a < T or lenK b < T or a,b same cycle at dist < T
  let bad1 : Equiv.Perm (Fin k) → Fin k → Fin k → Prop := fun π a b =>
    (lenK k π a : ℝ) < T ∨ (lenK k π b : ℝ) < T
  let bad2 : Equiv.Perm (Fin k) → Fin k → Fin k → Prop := fun π a b =>
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) < T ∧
      ((π : Fin k → Fin k)^[r] a = b ∨ (π : Fin k → Fin k)^[r] b = a)
  have hdiff_imp : ∀ (π : Equiv.Perm (Fin k)) (a b : Fin k),
      h1Fn k s₀ π ≠ h1Fn k s₀ (π * Equiv.swap a b) → bad1 π a b ∨ bad2 π a b := by
    intro π a b hne
    by_contra hgood; dsimp only [bad1, bad2] at hgood; push Not at hgood
    rcases hgood with ⟨⟨haT, hbT⟩, hno2⟩
    apply hne
    by_cases hab : a = b
    · subst hab; rw [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
    · have hpt_eq : ∀ x : Fin k,
          tent s₀ ((lenK k π x : ℝ) / (k : ℝ)) =
          tent s₀ ((lenK k (π * Equiv.swap a b) x : ℝ) / (k : ℝ)) := by
        intro x
        by_cases hxa : π.SameCycle x a
        · by_cases hab_sc : π.SameCycle a b
          · obtain ⟨d, hdlt, hdb⟩ := sameCycle_iff_exists_lt_lenK.mp hab_sc
            have hd1 : 1 ≤ d := by
              by_contra h0; have : d = 0 := by omega
              subst this; exact hab hdb
            have hdT : T ≤ (d : ℝ) := by
              by_contra hlt; push Not at hlt
              exact (hno2 d hd1 hlt).1 hdb
            have hremT : T ≤ ((lenK k π a - d : ℕ) : ℝ) := by
              by_contra hlt; push Not at hlt
              have hrev : (π : Fin k → Fin k)^[lenK k π a - d] b = a := by
                rw [← hdb, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hdlt),
                  iterate_lenK]
              exact (hno2 (lenK k π a - d) (by omega) hlt).2 hrev
            have h1 : 3 / s₀ ≤ (lenK k π x : ℝ) / (k : ℝ) := by
              rw [lenK_eq_of_sameCycle hxa.symm, div_le_div_iff₀ hspos hkpos_r]
              have := (div_le_iff₀ hspos).mp haT; linarith
            have h2 : 3 / s₀ ≤ (lenK k (π * Equiv.swap a b) x : ℝ) / (k : ℝ) := by
              rcases lenK_mul_swap_split π hab hd1 hdlt hdb x hxa.symm with heq | heq
              · rw [heq, div_le_div_iff₀ hspos hkpos_r]
                have := (div_le_iff₀ hspos).mp hdT; linarith
              · rw [heq, div_le_div_iff₀ hspos hkpos_r]
                have := (div_le_iff₀ hspos).mp hremT; linarith
            rw [tent_eq_zero_of_ge hspos h1, tent_eq_zero_of_ge hspos h2]
          · have h1 : 3 / s₀ ≤ (lenK k π x : ℝ) / (k : ℝ) := by
              rw [lenK_eq_of_sameCycle hxa.symm, div_le_div_iff₀ hspos hkpos_r]
              have := (div_le_iff₀ hspos).mp haT; linarith
            have h2 : 3 / s₀ ≤ (lenK k (π * Equiv.swap a b) x : ℝ) / (k : ℝ) := by
              rw [lenK_mul_swap_merge π hab_sc x (Or.inl hxa), Nat.cast_add,
                div_le_div_iff₀ hspos hkpos_r]
              have := (div_le_iff₀ hspos).mp haT; nlinarith [Nat.cast_nonneg (α := ℝ) (lenK k π b)]
            rw [tent_eq_zero_of_ge hspos h1, tent_eq_zero_of_ge hspos h2]
        · by_cases hxb : π.SameCycle x b
          · have hab_sc : ¬ π.SameCycle a b := fun h => hxa (hxb.trans h.symm)
            have h1 : 3 / s₀ ≤ (lenK k π x : ℝ) / (k : ℝ) := by
              rw [lenK_eq_of_sameCycle hxb.symm, div_le_div_iff₀ hspos hkpos_r]
              have := (div_le_iff₀ hspos).mp hbT; linarith
            have h2 : 3 / s₀ ≤ (lenK k (π * Equiv.swap a b) x : ℝ) / (k : ℝ) := by
              rw [lenK_mul_swap_merge π hab_sc x (Or.inr hxb), Nat.cast_add,
                div_le_div_iff₀ hspos hkpos_r]
              have := (div_le_iff₀ hspos).mp hbT; nlinarith [Nat.cast_nonneg (α := ℝ) (lenK k π a)]
            rw [tent_eq_zero_of_ge hspos h1, tent_eq_zero_of_ge hspos h2]
          · rw [lenK_mul_swap_not_sameCycle π hxa hxb]
      have hk0 : 0 < k := by omega
      simp only [h1Fn, hk0, ↓reduceDIte]
      congr 1; ext x; exact hpt_eq x
  have hsq_le : ∀ (π : Equiv.Perm (Fin k)) (a b : Fin k),
      (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2 ≤
        (1 / (4 * s₀ ^ 2)) *
          ((if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) +
           (if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) +
           (if bad2 π a b then (1 : ℝ) else 0)) := by
    intro π a b
    have hbd : ∀ τ : Equiv.Perm (Fin k), 0 ≤ h1Fn k s₀ τ ∧ h1Fn k s₀ τ ≤ 1 / (2 * s₀) := fun τ =>
      ⟨h1Fn_nonneg hk1 s₀ τ, h1Fn_le hk1 τ fun x => tent_le s₀ _ hspos⟩
    have hmax : (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2 ≤ 1 / (4 * s₀ ^ 2) := by
      have habs : |h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)| ≤ 1 / (2 * s₀) := by
        rw [abs_le]; constructor <;> linarith [(hbd π).1, (hbd π).2, (hbd (π * Equiv.swap a b)).1,
          (hbd (π * Equiv.swap a b)).2]
      calc (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2
          = |h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (2 * s₀)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 1 / (4 * s₀ ^ 2) := by ring
    by_cases heq : h1Fn k s₀ π = h1Fn k s₀ (π * Equiv.swap a b)
    · rw [heq, sub_self, zero_pow (by norm_num)]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ _) _ <;> split_ifs <;> norm_num
    · have h1ge : 1 ≤ (if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) +
          (if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) +
          (if bad2 π a b then (1 : ℝ) else 0) := by
        rcases hdiff_imp π a b heq with (ha | hb) | h2
        · simp only [ha, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hb, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
      calc (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2
          ≤ (1 / (4 * s₀ ^ 2)) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1ge (by positivity)
  -- Bound the expectation of the three indicators
  let Lsmall : Finset ℕ := (Finset.Icc 1 k).filter (fun ℓ : ℕ => (ℓ : ℝ) < T)
  have h1_avg : unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
      ∑ a : Fin k, ∑ _b : Fin k, if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) ≤ 3 / s₀ := by
    have hsimp : ∀ π : Equiv.Perm (Fin k),
        (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ _b : Fin k,
          (if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) =
        (1 / (k : ℝ)) * ∑ a : Fin k, ∑ ℓ ∈ Lsmall,
          (if lenK k π a = ℓ then (1 : ℝ) else 0) := by
      intro π
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos_r
      have hpart : ∀ a : Fin k, (if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) =
          ∑ ℓ ∈ Lsmall, (if lenK k π a = ℓ then (1 : ℝ) else 0) := by
        intro a
        rw [Finset.sum_ite_eq]
        have hpos1 : 1 ≤ lenK k π a := lenK_pos k π a
        simp only [Lsmall, Finset.mem_filter, Finset.mem_Icc, hpos1, lenK_le k π a, and_self, true_and]
      simp_rw [hpart]; field_simp [hk0]
    simp_rw [hsimp]
    rw [unifK_smul, unifK_sum]
    have ha : ∀ a : Fin k, unifK k (fun π => ∑ ℓ ∈ Lsmall,
        if lenK k π a = ℓ then (1 : ℝ) else 0) ≤ 3 / s₀ := by
      intro a
      rw [unifK_sum]
      have hterm : ∀ ℓ ∈ Lsmall,
          unifK k (fun π => if lenK k π a = ℓ then (1 : ℝ) else 0) = 1 / (k : ℝ) := by
        intro ℓ hℓ
        have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
        exact prob_lenK_eq k a hm.1 hm.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Lsmall.card : ℝ) ≤ T := by
        let M := Nat.floor T
        have hsub : Lsmall ⊆ Finset.Icc 1 M := by
          intro ℓ hℓ
          rcases Finset.mem_filter.mp hℓ with ⟨h1, hlt⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, Nat.le_floor (le_of_lt hlt)⟩
        have hc : Lsmall.card ≤ M := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
      calc (Lsmall.card : ℝ) * (1 / (k : ℝ))
          ≤ T * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3 / s₀ := by dsimp [T]; field_simp [ne_of_gt hspos, ne_of_gt hkpos_r]
    calc (1 / (k : ℝ)) * ∑ a : Fin k, unifK k (fun π =>
            ∑ ℓ ∈ Lsmall, if lenK k π a = ℓ then (1 : ℝ) else 0)
        ≤ (1 / (k : ℝ)) * ∑ _a : Fin k, (3 / s₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) (by positivity)
      _ = 3 / s₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hkpos_r]
  have h2_avg : unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
      ∑ _a : Fin k, ∑ b : Fin k, if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) ≤ 3 / s₀ := by
    have heq : (fun π : Equiv.Perm (Fin k) => (1 / ((k : ℝ) ^ 2)) *
        ∑ _a : Fin k, ∑ b : Fin k, if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) =
        fun π => (1 / ((k : ℝ) ^ 2)) *
        ∑ a : Fin k, ∑ _b : Fin k, if (lenK k π a : ℝ) < T then (1 : ℝ) else 0 := by
      ext π; congr 1; exact Finset.sum_comm
    rw [heq]; exact h1_avg
  have h3_avg : unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
      ∑ a : Fin k, ∑ b : Fin k, if bad2 π a b then (1 : ℝ) else 0) ≤ 6 / s₀ := by
    have hdet : ∀ π : Equiv.Perm (Fin k),
        (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k, (if bad2 π a b then (1 : ℝ) else 0) ≤
        6 / s₀ := by
      intro π
      let M := Nat.floor T
      have ha : ∀ a : Fin k,
          ∑ b : Fin k, (if bad2 π a b then (1 : ℝ) else 0) ≤ 2 * (M : ℝ) := by
        intro a
        have hsub : Finset.univ.filter (fun b : Fin k => bad2 π a b) ⊆
            ((Finset.Icc 1 M).image (fun r => (π : Fin k → Fin k)^[r] a)) ∪
            ((Finset.Icc 1 M).image (fun r => ((π⁻¹ : Equiv.Perm (Fin k)) : Fin k → Fin k)^[r] a)) := by
          intro b hb
          rcases (Finset.mem_filter.mp hb).2 with ⟨r, hr1, hrT, hforw | hback⟩
          · have hrM : r ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hr1, Nat.le_floor (le_of_lt hrT)⟩
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hrM, hforw⟩)
          · have hrM : r ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hr1, Nat.le_floor (le_of_lt hrT)⟩
            have hinv : ((π⁻¹ : Equiv.Perm (Fin k)) : Fin k → Fin k)^[r] a = b := by
              rw [← hback, ← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
              rw [inv_pow, Equiv.Perm.inv_def]; exact Equiv.symm_apply_apply (π ^ r) b
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hrM, hinv⟩)
        rw [Finset.sum_boole]
        have hc : (Finset.univ.filter (fun b : Fin k => bad2 π a b)).card ≤ 2 * M := by
          calc (Finset.univ.filter (fun b : Fin k => bad2 π a b)).card
              ≤ (((Finset.Icc 1 M).image (fun r => (π : Fin k → Fin k)^[r] a)) ∪
                 ((Finset.Icc 1 M).image (fun r => ((π⁻¹ : Equiv.Perm (Fin k)) : Fin k → Fin k)^[r] a))).card :=
                Finset.card_le_card hsub
            _ ≤ ((Finset.Icc 1 M).image (fun r => (π : Fin k → Fin k)^[r] a)).card +
                ((Finset.Icc 1 M).image (fun r => ((π⁻¹ : Equiv.Perm (Fin k)) : Fin k → Fin k)^[r] a)).card :=
                Finset.card_union_le _ _
            _ ≤ (Finset.Icc 1 M).card + (Finset.Icc 1 M).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ ≤ 2 * M := by rw [Nat.card_Icc]; omega
        exact_mod_cast hc
      have hM : (M : ℝ) ≤ T := Nat.floor_le (by positivity)
      calc (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k, (if bad2 π a b then (1 : ℝ) else 0)
          ≤ (1 / ((k : ℝ) ^ 2)) * ∑ _a : Fin k, (2 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) (by positivity)
        _ = (1 / ((k : ℝ) ^ 2)) * ((k : ℝ) * (2 * (M : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (1 / ((k : ℝ) ^ 2)) * ((k : ℝ) * (2 * T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by positivity)
        _ = 6 / s₀ := by dsimp [T]; field_simp [ne_of_gt hspos, ne_of_gt hkpos_r]; ring
    calc unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
            ∑ a : Fin k, ∑ b : Fin k, if bad2 π a b then (1 : ℝ) else 0)
        ≤ unifK k (fun _ => 6 / s₀) := unifK_mono hdet
      _ = 6 / s₀ := unifK_const k _
  -- Combine
  have hcomb : unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
      ∑ a : Fin k, ∑ b : Fin k, (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2) ≤
      (1 / (4 * s₀ ^ 2)) * (12 / s₀) := by
    have hpt : ∀ π, (1 / ((k : ℝ) ^ 2)) *
        ∑ a : Fin k, ∑ b : Fin k, (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2 ≤
        (1 / (4 * s₀ ^ 2)) *
          ((1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ _b : Fin k, (if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) +
           (1 / ((k : ℝ) ^ 2)) * ∑ _a : Fin k, ∑ b : Fin k, (if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) +
           (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k, (if bad2 π a b then (1 : ℝ) else 0)) := by
      intro π
      have h1 : (1 / ((k : ℝ) ^ 2)) *
          ∑ a : Fin k, ∑ b : Fin k, (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2 ≤
          (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k,
            ((1 / (4 * s₀ ^ 2)) *
              ((if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) +
               (if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) +
               (if bad2 π a b then (1 : ℝ) else 0))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hsq_le π a b) (by positivity)
      refine h1.trans (le_of_eq ?_)
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    calc unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
            ∑ a : Fin k, ∑ b : Fin k, (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2)
        ≤ (1 / (4 * s₀ ^ 2)) *
            (unifK k (fun π => (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ _b : Fin k,
                if (lenK k π a : ℝ) < T then (1 : ℝ) else 0) +
             unifK k (fun π => (1 / ((k : ℝ) ^ 2)) * ∑ _a : Fin k, ∑ b : Fin k,
                if (lenK k π b : ℝ) < T then (1 : ℝ) else 0) +
             unifK k (fun π => (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k,
                if bad2 π a b then (1 : ℝ) else 0)) := by
          rw [← unifK_add, ← unifK_add, ← unifK_smul]
          exact unifK_mono hpt
      _ ≤ (1 / (4 * s₀ ^ 2)) * (3 / s₀ + 3 / s₀ + 6 / s₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / (4 * s₀ ^ 2)) * (12 / s₀) := by ring
  calc (1 / 2 : ℝ) * unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
          ∑ a : Fin k, ∑ b : Fin k, (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2)
      ≤ (1 / 2 : ℝ) * ((1 / (4 * s₀ ^ 2)) * (12 / s₀)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = 3 / (2 * s₀ ^ 3) := by field_simp [ne_of_gt hspos]; ring

/-! ## Section 4: Spectral Jensen and Main Theorem `covK_lower_bound` -/

theorem covK_lower_bound :
    ∃ c_lo : ℝ, ∃ K₀ : ℕ, 0 < c_lo ∧ 16 ≤ K₀ ∧
      ∀ (k : ℕ) (s η : ℝ), K₀ ≤ k → 0 ≤ s → s ≤ (k : ℝ) ^ (1 / 5 : ℝ) →
        (1 / 4 : ℝ) ≤ η → η ≤ 1 →
        ∃ g, bl g ∧ c_lo / (1 + s) ^ 2 ≤ covK k s η g := by
  refine ⟨Real.exp (-672) / (448 * 256), 100000, by positivity, by norm_num, ?_⟩
  intro k s η hk hs0 hs_le hη_lo hη_hi
  have hspos : 0 < max 4 s := lt_of_lt_of_le (by norm_num) (le_max_left 4 s)
  set s₀ : ℝ := max 4 s
  have hs₀4 : 4 ≤ s₀ := le_max_left 4 s
  have hs_le_s₀ : s ≤ s₀ := le_max_right 4 s
  have hη_pos : 0 < η := by linarith
  have hk1 : 1 ≤ k := by omega
  have h10_le : (10 : ℝ) ≤ (k : ℝ) ^ (1 / 5 : ℝ) := by
    have hk_r : (10 : ℝ) ^ (5 : ℕ) ≤ (k : ℝ) := by
      have : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [show (10 : ℝ) ^ (5 : ℕ) = 100000 by norm_num]
    calc (10 : ℝ) = ((10 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (k : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hk_r (by positivity)
  have hs₀_le_pow : s₀ ≤ (k : ℝ) ^ (1 / 5 : ℝ) := max_le (by linarith) hs_le
  have hs₀_pow5 : s₀ ^ 5 ≤ (k : ℝ) := by
    calc s₀ ^ 5 = s₀ ^ (5 : ℝ) := (Real.rpow_natCast s₀ 5).symm
      _ ≤ ((k : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hs₀_le_pow (by positivity)
      _ = (k : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
  have hks : 256 * s₀ ≤ (k : ℝ) := by
    have h4 : (256 : ℝ) ≤ s₀ ^ 4 := by
      calc (256 : ℝ) = 4 ^ 4 := by norm_num
        _ ≤ s₀ ^ 4 := pow_le_pow_left₀ (by norm_num) hs₀4 4
    have : 256 * s₀ ≤ s₀ ^ 5 := by
      calc 256 * s₀ ≤ s₀ ^ 4 * s₀ := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = s₀ ^ 5 := by ring
    linarith
  refine ⟨testG s₀ η, testG_bl hs₀4 (by linarith) hη_hi, ?_⟩
  -- Rewrite covK as ⟨f, P_t f⟩ for centered f
  rw [covK_eq_inner_centered hk1]
  let h : Equiv.Perm (Fin k) → ℝ := fun π => testG s₀ η (fun i => η * ranksK k π i)
  let f : Equiv.Perm (Fin k) → ℝ := fun π => h π - unifK k h
  change Real.exp (-672) / (448 * 256) / (1 + s) ^ 2 ≤ unifK k (fun π => f π * P_t k s f π)
  have hh_eq : h = fun π => η * h1Fn k s₀ π := by
    ext π; exact testG_ranksK_eq hk1 hs₀4 hη_pos π
  have hf_eq : f = fun π => η * (h1Fn k s₀ π - unifK k (h1Fn k s₀)) := by
    ext π; dsimp [f]; rw [hh_eq, unifK_smul]; ring
  have hVar_ge : η ^ 2 / (448 * s₀ ^ 2) ≤ unifK k (fun π => (f π) ^ 2) := by
    have hrew : (fun π => (f π) ^ 2) = fun π => η ^ 2 * (h1Fn k s₀ π - unifK k (h1Fn k s₀)) ^ 2 := by
      ext π; rw [hf_eq]; ring
    rw [hrew, unifK_smul]
    calc η ^ 2 / (448 * s₀ ^ 2) = η ^ 2 * (1 / (448 * s₀ ^ 2)) := by ring
      _ ≤ η ^ 2 * unifK k (fun π => (h1Fn k s₀ π - unifK k (h1Fn k s₀)) ^ 2) :=
          mul_le_mul_of_nonneg_left (var_h1Fn_ge hs₀4 hks) (sq_nonneg η)
  have hVar_pos : 0 < unifK k (fun π => (f π) ^ 2) :=
    lt_of_lt_of_le (by positivity) hVar_ge
  have hDir_le : unifK k (fun π => f π * (f π - K_op k f π)) ≤ 3 * η ^ 2 / (2 * s₀ ^ 3) := by
    have hshift : unifK k (fun π => f π * (f π - K_op k f π)) =
        η ^ 2 * unifK k (fun π => h1Fn k s₀ π * (h1Fn k s₀ π - K_op k (h1Fn k s₀) π)) := by
      rw [dirichlet_eq_half_sq_avg hk1, dirichlet_eq_half_sq_avg hk1]
      have hsq : ∀ π a b, (f π - f (π * Equiv.swap a b)) ^ 2 =
          η ^ 2 * (h1Fn k s₀ π - h1Fn k s₀ (π * Equiv.swap a b)) ^ 2 := fun π a b => by
        rw [hf_eq]; ring
      simp_rw [hsq, ← Finset.mul_sum, mul_left_comm (1 / ((k : ℝ) ^ 2)) (η ^ 2)]
      rw [unifK_smul]; ring
    rw [hshift]
    calc η ^ 2 * unifK k (fun π => h1Fn k s₀ π * (h1Fn k s₀ π - K_op k (h1Fn k s₀) π))
        ≤ η ^ 2 * (3 / (2 * s₀ ^ 3)) :=
          mul_le_mul_of_nonneg_left (dirichlet_h1Fn_le hs₀4 hks) (sq_nonneg η)
      _ = 3 * η ^ 2 / (2 * s₀ ^ 3) := by ring
  -- Spectral Jensen on exp(-s * λ_i)
  set V := unifK k (fun π => (f π) ^ 2)
  have hV_sum : ∑ i : Equiv.Perm (Fin k), (specCoeff k f i) ^ 2 = V :=
    (unifK_sq_eq_sum_specCoeff_sq k f).symm
  have hD_sum : ∑ i : Equiv.Perm (Fin k), (specCoeff k f i) ^ 2 * eigVal k i =
      unifK k (fun π => f π * (f π - K_op k f π)) :=
    (unifK_dirichlet_eq_sum_specCoeff_sq k f).symm
  rw [unifK_P_t_inner_eq_sum_specCoeff_sq]
  let w : Equiv.Perm (Fin k) → ℝ := fun i => (specCoeff k f i) ^ 2 / V
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), 0 ≤ w i :=
    fun i _ => div_nonneg (sq_nonneg _) (le_of_lt hVar_pos)
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), w i = 1 := by
    simp only [w, ← Finset.sum_div, hV_sum, div_self (ne_of_gt hVar_pos)]
  have hjensen := convexOn_exp.map_sum_le hw0 hw1 (fun _ _ => Set.mem_univ _)
    (p := fun i => -s * eigVal k i)
  simp only [smul_eq_mul] at hjensen
  have hmean : ∑ i : Equiv.Perm (Fin k), w i * (-s * eigVal k i) =
      -s * (unifK k (fun π => f π * (f π - K_op k f π)) / V) := by
    have : ∀ i, w i * (-s * eigVal k i) = (-s / V) * ((specCoeff k f i) ^ 2 * eigVal k i) := by
      intro i; dsimp [w]; ring
    simp_rw [this, ← Finset.mul_sum, hD_sum]; ring
  rw [hmean] at hjensen
  have hP_ge : V * Real.exp (-s * (unifK k (fun π => f π * (f π - K_op k f π)) / V)) ≤
      ∑ i : Equiv.Perm (Fin k), (specCoeff k f i) ^ 2 * Real.exp (-s * eigVal k i) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hVar_pos)
    refine hmul.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]; field_simp [ne_of_gt hVar_pos]
  have hexp_arg : -672 ≤ -s * (unifK k (fun π => f π * (f π - K_op k f π)) / V) := by
    have hrat : unifK k (fun π => f π * (f π - K_op k f π)) / V ≤ 672 / s₀ := by
      rw [div_le_iff₀ hVar_pos]
      calc unifK k (fun π => f π * (f π - K_op k f π))
          ≤ 3 * η ^ 2 / (2 * s₀ ^ 3) := hDir_le
        _ = (672 / s₀) * (η ^ 2 / (448 * s₀ ^ 2)) := by field_simp [ne_of_gt hspos]; ring
        _ ≤ (672 / s₀) * V := mul_le_mul_of_nonneg_left hVar_ge (by positivity)
    have hs_rat : s * (unifK k (fun π => f π * (f π - K_op k f π)) / V) ≤ 672 := by
      calc s * (unifK k (fun π => f π * (f π - K_op k f π)) / V)
          ≤ s * (672 / s₀) := mul_le_mul_of_nonneg_left hrat hs0
        _ ≤ s₀ * (672 / s₀) := mul_le_mul_of_nonneg_right hs_le_s₀ (by positivity)
        _ = 672 := by field_simp [ne_of_gt hspos]
    linarith
  have hs₀_le_4 : s₀ ≤ 4 * (1 + s) := max_le (by linarith) (by linarith)
  have hV_final : 1 / (448 * 256 * (1 + s) ^ 2) ≤ V := by
    have h1 : (1 / 16 : ℝ) ≤ η ^ 2 := by nlinarith
    have h2 : s₀ ^ 2 ≤ 16 * (1 + s) ^ 2 := by nlinarith
    have h1s : (1 + s) ^ 2 ≠ 0 := by positivity
    calc 1 / (448 * 256 * (1 + s) ^ 2)
        = (1 / 16) / (448 * (16 * (1 + s) ^ 2)) := by field_simp [h1s]; ring
      _ ≤ η ^ 2 / (448 * (16 * (1 + s) ^ 2)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ η ^ 2 / (448 * s₀ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) (by nlinarith)
      _ ≤ V := hVar_ge
  have h1s : (1 + s) ^ 2 ≠ 0 := by positivity
  calc Real.exp (-672) / (448 * 256) / (1 + s) ^ 2
      = (1 / (448 * 256 * (1 + s) ^ 2)) * Real.exp (-672) := by field_simp [h1s]
    _ ≤ V * Real.exp (-s * (unifK k (fun π => f π * (f π - K_op k f π)) / V)) :=
        mul_le_mul hV_final (Real.exp_le_exp.mpr hexp_arg) (Real.exp_nonneg _) (le_of_lt hVar_pos)
    _ ≤ ∑ i : Equiv.Perm (Fin k), (specCoeff k f i) ^ 2 * Real.exp (-s * eigVal k i) := hP_ge

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymSplitMergeLower
