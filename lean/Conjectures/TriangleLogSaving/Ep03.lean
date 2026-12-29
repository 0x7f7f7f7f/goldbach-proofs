import Mathlib
import Conjectures.TriangleLogSaving.Ep03.Sieve

namespace Ep03Aux

open Finset Filter
open scoped Classical

noncomputable section

/-! ### Part 4: Big-Divisor Count, Non-Coprime Bound, Dyadic Assembly & Asymptotics -/

lemma sublist_prod_dvd : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ → l₁.prod ∣ l₂.prod := by
  intro l₁ l₂ h
  induction h with
  | slnil => exact dvd_refl 1
  | cons a _ ih => rw [List.prod_cons]; exact dvd_mul_of_dvd_right ih a
  | cons_cons a _ ih => rw [List.prod_cons, List.prod_cons]; exact mul_dvd_mul_left a ih

lemma list_pow_lt_prod_pow {n : ℕ} (_hn : 1 ≤ n) :
    ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, n < x ^ 32) → n ^ l.length < l.prod ^ 32 := by
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons x xs ih =>
    intro _ hall
    cases xs with
    | nil =>
      simpa using hall x (List.mem_cons_self ..)
    | cons y ys =>
      have hx : n < x ^ 32 := hall x (List.mem_cons_self ..)
      have hxs : n ^ (y :: ys).length < (y :: ys).prod ^ 32 :=
        ih (List.cons_ne_nil y ys) (fun z hz => hall z (List.mem_cons_of_mem x hz))
      rw [List.length_cons, pow_succ', List.prod_cons, mul_pow]
      exact Nat.mul_lt_mul'' hx hxs

lemma multiset_le_list_prod_mem :
    ∀ (L : List ℕ) (m : Multiset ℕ), m ≤ (L : Multiset ℕ) → m.prod ∈ (L.sublists.map List.prod).toFinset := by
  intro L
  induction L with
  | nil =>
    intro m hm
    have hm0 : m = 0 := Multiset.le_zero.mp hm
    subst hm0
    simp
  | cons a t ih =>
    intro m hm
    by_cases ha : a ∈ m
    · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha
      have hm' : m' ≤ (t : Multiset ℕ) := by
        rw [Multiset.le_iff_count] at hm ⊢
        intro x
        have h1 := hm x
        rw [← Multiset.cons_coe] at h1
        by_cases hxa : x = a
        · subst hxa; simp only [Multiset.count_cons_self] at h1; omega
        · simp only [Multiset.count_cons_of_ne hxa] at h1; exact h1
      have hmem := ih m' hm'
      rw [List.mem_toFinset, List.mem_map] at hmem ⊢
      obtain ⟨s, hs, hsp⟩ := hmem
      refine ⟨a :: s, List.mem_sublists.mpr ((List.mem_sublists.mp hs).cons_cons a), ?_⟩
      simp [hsp]
    · have hmt : m ≤ (t : Multiset ℕ) := by
        rw [Multiset.le_iff_count] at hm ⊢
        intro x
        by_cases hxa : x = a
        · subst hxa
          have : Multiset.count x m = 0 := Multiset.count_eq_zero.mpr ha
          omega
        · have h1 := hm x
          rw [← Multiset.cons_coe, Multiset.count_cons_of_ne hxa] at h1
          exact h1
      have hmem := ih m hmt
      rw [List.mem_toFinset, List.mem_map] at hmem ⊢
      obtain ⟨s, hs, hsp⟩ := hmem
      exact ⟨s, List.mem_sublists.mpr ((List.mem_sublists.mp hs).cons a), hsp⟩

lemma list_count_filter_of_pos {α : Type*} [DecidableEq α] (f : α → Bool) (a : α)
    (ha : f a = true) : ∀ l : List α, List.count a (l.filter f) = List.count a l := by
  intro l
  induction l with
  | nil => simp
  | cons b t ih =>
    by_cases hfb : f b = true
    · simp only [List.filter_cons_of_pos hfb, List.count_cons, ih]
    · have hne : b ≠ a := fun heq => hfb (heq ▸ ha)
      rw [List.filter_cons_of_neg hfb, List.count_cons, beq_eq_false_iff_ne.mpr hne, ih]
      simp

lemma big_divisors_card_le (n : ℕ) (hn : 1 ≤ n) :
    (n.divisors.filter (fun g => ∀ l : ℕ, l.Prime → l ∣ g → n < l ^ 32)).card ≤ 2 ^ 31 := by
  let L := n.primeFactorsList.filter (fun l => decide (n < l ^ 32))
  have hlen : L.length ≤ 31 := by
    by_contra h
    have h32 : 32 ≤ L.length := by omega
    have hne : L ≠ [] := by intro he; rw [he] at h32; simp at h32
    have hprod_dvd : L.prod ∣ n := by
      have h1 : L.prod ∣ n.primeFactorsList.prod := sublist_prod_dvd List.filter_sublist
      rwa [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at h1
    have hprod_le : L.prod ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    have hpow_gt : n ^ L.length < L.prod ^ 32 :=
      list_pow_lt_prod_pow hn L hne (fun l hl => of_decide_eq_true (List.mem_filter.mp hl).2)
    have hpow_le : n ^ 32 ≤ n ^ L.length := Nat.pow_le_pow_right hn h32
    have hprod_pow : L.prod ^ 32 ≤ n ^ 32 := Nat.pow_le_pow_left hprod_le 32
    omega
  have hsub : n.divisors.filter (fun g => ∀ l : ℕ, l.Prime → l ∣ g → n < l ^ 32) ⊆
      (L.sublists.map List.prod).toFinset := by
    intro g hg
    obtain ⟨hgd, hbig⟩ := mem_filter.mp hg
    have hg0 : g ≠ 0 := (Nat.pos_of_mem_divisors hgd).ne'
    have hgn : g ∣ n := Nat.dvd_of_mem_divisors hgd
    have hle_ms : (g.primeFactorsList : Multiset ℕ) ≤ (L : Multiset ℕ) := by
      rw [Multiset.le_iff_count]
      intro p
      simp only [Multiset.coe_count, L]
      by_cases hpg : p ∈ g.primeFactorsList
      · have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hpg
        have hpdg : p ∣ g := Nat.dvd_of_mem_primeFactorsList hpg
        have hpbig : decide (n < p ^ 32) = true := decide_eq_true (hbig p hpp hpdg)
        rw [list_count_filter_of_pos _ p hpbig]
        obtain ⟨k, hgk⟩ := hgn
        have hk0 : k ≠ 0 := right_ne_zero_of_mul (hgk ▸ (by omega : n ≠ 0))
        have hperm := Nat.perm_primeFactorsList_mul hg0 hk0
        rw [hgk, hperm.count_eq, List.count_append]
        exact Nat.le_add_right _ _
      · rw [List.count_eq_zero.mpr hpg]
        exact Nat.zero_le _
    have hmem := multiset_le_list_prod_mem L (g.primeFactorsList : Multiset ℕ) hle_ms
    simpa [Nat.prod_primeFactorsList hg0] using hmem
  calc (n.divisors.filter (fun g => ∀ l : ℕ, l.Prime → l ∣ g → n < l ^ 32)).card
      ≤ (L.sublists.map List.prod).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L.sublists.map List.prod).length := List.toFinset_card_le _
    _ = 2 ^ L.length := by rw [List.length_map, List.length_sublists]
    _ ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlen

lemma trivi_linear_solutions_bound (n a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let g := Nat.gcd a b
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq => a * pq.1 + b * pq.2 = n)).card ≤
      g * n / (a * b) + 1 := by
  intro g
  let S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq => a * pq.1 + b * pq.2 = n)
  change S.card ≤ _
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨⟨p₀, q₀⟩, hpq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hrel₀ : a * p₀ + b * q₀ = n := (mem_filter.mp hpq₀).2
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgn : g ∣ n := by
    rw [← hrel₀]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) p₀)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) q₀)
  let a₁ := a / g
  let b₁ := b / g
  let n₁ := n / g
  have ha_eq : g * a₁ = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b₁ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hn_eq : g * n₁ = n := Nat.mul_div_cancel' hgn
  have hcop : Nat.Coprime a₁ b₁ := Nat.coprime_div_gcd_div_gcd hgpos
  have ha₁ : 1 ≤ a₁ := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hgpos
  have hb₁ : 1 ≤ b₁ := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hgpos
  have hrel₁ : a₁ * p₀ + b₁ * q₀ = n₁ := by
    have : g * (a₁ * p₀ + b₁ * q₀) = g * n₁ := by
      calc g * (a₁ * p₀ + b₁ * q₀) = (g * a₁) * p₀ + (g * b₁) * q₀ := by ring
        _ = a * p₀ + b * q₀ := by rw [ha_eq, hb_eq]
        _ = n := hrel₀
        _ = g * n₁ := hn_eq.symm
    exact mul_left_cancel₀ hgpos.ne' this
  let r₀ := p₀ % b₁
  have hr₀ : r₀ < b₁ := Nat.mod_lt p₀ hb₁
  have hmod_all : ∀ p q, a * p + b * q = n → p % b₁ = r₀ := by
    intro p q heq
    have heq₁ : a₁ * p + b₁ * q = n₁ := by
      have : g * (a₁ * p + b₁ * q) = g * n₁ := by
        calc g * (a₁ * p + b₁ * q) = (g * a₁) * p + (g * b₁) * q := by ring
          _ = a * p + b * q := by rw [ha_eq, hb_eq]
          _ = n := heq
          _ = g * n₁ := hn_eq.symm
      exact mul_left_cancel₀ hgpos.ne' this
    have h1 : a₁ * p ≡ a₁ * p₀ [MOD b₁] := by
      have : a₁ * p + b₁ * q = a₁ * p₀ + b₁ * q₀ := heq₁.trans hrel₁.symm
      rw [Nat.ModEq]
      have hL : (a₁ * p + b₁ * q) % b₁ = (a₁ * p) % b₁ := by rw [Nat.add_mul_mod_self_left]
      have hR : (a₁ * p₀ + b₁ * q₀) % b₁ = (a₁ * p₀) % b₁ := by rw [Nat.add_mul_mod_self_left]
      rw [← hL, ← hR, this]
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm h1
  have hcard_le : S.card ≤ (Finset.Icc 0 (g * n / (a * b))).card := by
    refine Finset.card_le_card_of_injOn (fun pq => pq.1 / b₁) ?_ ?_
    · rintro ⟨p, q⟩ hpq
      have heq : a * p + b * q = n := (mem_filter.mp (Finset.mem_coe.mp hpq)).2
      have h1 : a * b * (p / b₁) ≤ g * n := by
        have hbp : b₁ * (p / b₁) ≤ p := Nat.mul_div_le p b₁
        calc a * b * (p / b₁) = a * (g * b₁) * (p / b₁) := by rw [hb_eq]
          _ = g * (a * (b₁ * (p / b₁))) := by ring
          _ ≤ g * (a * p) := Nat.mul_le_mul_left g (Nat.mul_le_mul_left a hbp)
          _ ≤ g * n := Nat.mul_le_mul_left g (by omega)
      exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨Nat.zero_le _,
        (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr (by linarith)⟩)
    · rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ hpq₂ hdiv
      dsimp only at hdiv
      have heq1 : a * p₁ + b * q₁ = n := (mem_filter.mp (Finset.mem_coe.mp hpq₁)).2
      have heq2 : a * p₂ + b * q₂ = n := (mem_filter.mp (Finset.mem_coe.mp hpq₂)).2
      have hm1 := hmod_all p₁ q₁ heq1
      have hm2 := hmod_all p₂ q₂ heq2
      have hp_eq : p₁ = p₂ := by
        rw [← Nat.div_add_mod p₁ b₁, ← Nat.div_add_mod p₂ b₁, hdiv, hm1, hm2]
      subst hp_eq
      have hq : b * q₁ = b * q₂ := by linarith [heq1, heq2]
      exact Prod.ext rfl (mul_left_cancel₀ (by omega : b ≠ 0) hq)
  exact hcard_le.trans (by simp)

lemma sig_card_root_bounds (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    let D := ((Finset.Icc 1 n).filter (fun j => j ^ k ≤ n)).card
    1 ≤ D ∧ D ^ k ≤ n ∧ n < (D + 1) ^ k := by
  intro D
  have hset : (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) = Finset.Icc 1 D := by
    -- Show it is a downward-closed subset of Icc 1 n containing 1
    have h1 : 1 ∈ (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, by simpa using hn⟩
    have hdown : ∀ x y, 1 ≤ x → x ≤ y → y ∈ (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) →
        x ∈ (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) := by
      intro x y hx hxy hy
      obtain ⟨hyI, hyp⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx, hxy.trans (mem_Icc.mp hyI).2⟩,
        (Nat.pow_le_pow_left hxy k).trans hyp⟩
    -- Prove by strong induction / maximal element
    have hne : ((Finset.Icc 1 n).filter (fun j => j ^ k ≤ n)).Nonempty := ⟨1, h1⟩
    let M := ((Finset.Icc 1 n).filter (fun j => j ^ k ≤ n)).max' hne
    have hM_mem : M ∈ (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) := Finset.max'_mem _ hne
    have heqM : (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) = Finset.Icc 1 M := by
      ext x
      simp only [mem_Icc]
      constructor
      · intro hx
        exact ⟨(mem_Icc.mp (mem_filter.mp hx).1).1, Finset.le_max' _ x hx⟩
      · rintro ⟨hx1, hxM⟩
        exact hdown x M hx1 hxM hM_mem
    have hDM : D = M := by
      unfold D; rw [heqM]; simp
    rwa [hDM]
  have hD1 : 1 ≤ D := by
    have : 1 ∈ Finset.Icc 1 D := hset ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, by simpa using hn⟩
    exact (mem_Icc.mp this).2
  have hDpow : D ^ k ≤ n := by
    have : D ∈ (Finset.Icc 1 n).filter (fun j => j ^ k ≤ n) := hset.symm ▸ mem_Icc.mpr ⟨hD1, le_rfl⟩
    exact (mem_filter.mp this).2
  have hDnext : n < (D + 1) ^ k := by
    by_contra h
    push Not at h
    have hle_n : D + 1 ≤ n := by
      have : D + 1 ≤ (D + 1) ^ k := Nat.le_self_pow (by omega : k ≠ 0) (D + 1)
      exact this.trans h
    have hmem : D + 1 ∈ Finset.Icc 1 D :=
      hset ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle_n⟩, h⟩
    have := (mem_Icc.mp hmem).2
    omega
  exact ⟨hD1, hDpow, hDnext⟩

lemma elem_structural {n a b u v r s : ℕ}
    (hodd_a : Odd a) (hodd_b : Odd b)
    (hu : u.Prime) (hv : v.Prime) (hr : r.Prime) (hs : s.Prime)
    (huv : u < v) (hrs : r < s)
    (hsig_a : (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ a) = {1, u, v})
    (hsig_b : (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ b) = {1, r, s})
    (hcop_n : Nat.Coprime n
      (((Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ a)).lcm id *
       ((Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ b)).lcm id))
    (ha_le : a ≤ n) (hb_le : b ≤ n) :
    3 ≤ u ∧ 3 ≤ v ∧ 3 ≤ r ∧ 3 ≤ s ∧
    u * v ∣ a ∧ r * s ∣ b ∧
    (u * v) ^ 8 ≤ n ∧ (r * s) ^ 8 ≤ n ∧
    (∀ l, l.Prime → l ∣ a / (u * v) → n < l ^ 32) ∧
    (∀ l, l.Prime → l ∣ b / (r * s) → n < l ^ 32) ∧
    Nat.Coprime n u ∧ Nat.Coprime n v ∧ Nat.Coprime n r ∧ Nat.Coprime n s := by
  have hu_mem : u ∈ (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ a) := by rw [hsig_a]; simp
  have hv_mem : v ∈ (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ a) := by rw [hsig_a]; simp
  have hr_mem : r ∈ (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ b) := by rw [hsig_b]; simp
  have hs_mem : s ∈ (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ b) := by rw [hsig_b]; simp
  have hua : u ∣ a := (mem_filter.mp hu_mem).2.2
  have hva : v ∣ a := (mem_filter.mp hv_mem).2.2
  have hrb : r ∣ b := (mem_filter.mp hr_mem).2.2
  have hsb : s ∣ b := (mem_filter.mp hs_mem).2.2
  have hu16 : u ^ 16 ≤ n := (mem_filter.mp hu_mem).2.1
  have hv16 : v ^ 16 ≤ n := (mem_filter.mp hv_mem).2.1
  have hr16 : r ^ 16 ≤ n := (mem_filter.mp hr_mem).2.1
  have hs16 : s ^ 16 ≤ n := (mem_filter.mp hs_mem).2.1
  have hu3 : 3 ≤ u := by
    have := hu.two_le
    have hne2 : u ≠ 2 := fun h => by
      subst h; obtain ⟨k, hk⟩ := hua; obtain ⟨m, hm⟩ := hodd_a; omega
    omega
  have hv3 : 3 ≤ v := by omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    have hne2 : r ≠ 2 := fun h => by
      subst h; obtain ⟨k, hk⟩ := hrb; obtain ⟨m, hm⟩ := hodd_b; omega
    omega
  have hs3 : 3 ≤ s := by omega
  have huva : u * v ∣ a := ((Nat.coprime_primes hu hv).mpr huv.ne).mul_dvd_of_dvd_of_dvd hua hva
  have hrsb : r * s ∣ b := ((Nat.coprime_primes hr hs).mpr hrs.ne).mul_dvd_of_dvd_of_dvd hrb hsb
  have huv8 : (u * v) ^ 8 ≤ n := by
    have h1 : ((u * v) ^ 8) ^ 2 = u ^ 16 * v ^ 16 := by ring
    have h2 : u ^ 16 * v ^ 16 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hu16 hv16
    nlinarith
  have hrs8 : (r * s) ^ 8 ≤ n := by
    have h1 : ((r * s) ^ 8) ^ 2 = r ^ 16 * s ^ 16 := by ring
    have h2 : r ^ 16 * s ^ 16 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr16 hs16
    nlinarith
  have hrough : ∀ {x p₁ p₂ : ℕ}, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ * p₂ ∣ x → x ≤ n →
      (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ x) = {1, p₁, p₂} →
      ∀ l, l.Prime → l ∣ x / (p₁ * p₂) → n < l ^ 32 := by
    intro x p₁ p₂ hp₁ hp₂ hp12 hpx hxle hsig l hl hld
    by_contra h
    push Not at h
    have hl16 : l ^ 16 ≤ n := (Nat.pow_le_pow_right hl.pos (by decide : 16 ≤ 32)).trans h
    have hl_le : l ≤ n := (Nat.le_self_pow (by decide : 16 ≠ 0) l).trans hl16
    have hlx : l ∣ x := hld.trans (Nat.div_dvd_of_dvd hpx)
    have hl_mem : l ∈ ({1, p₁, p₂} : Finset ℕ) :=
      hsig ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.pos, hl_le⟩, hl16, hlx⟩
    simp only [mem_insert, mem_singleton] at hl_mem
    have hl_eq : l = p₁ ∨ l = p₂ := by
      rcases hl_mem with h1 | h2 | h3
      · exact (hl.ne_one h1).elim
      · exact Or.inl h2
      · exact Or.inr h3
    have hl2_dvd : l ^ 2 ∣ x := by
      have hmul : p₁ * p₂ * (x / (p₁ * p₂)) = x := Nat.mul_div_cancel' hpx
      rw [← hmul, sq]
      rcases hl_eq with rfl | rfl
      · exact mul_dvd_mul (dvd_mul_right l p₂) hld
      · exact mul_dvd_mul (dvd_mul_left l p₁) hld
    have hl2_16 : (l ^ 2) ^ 16 ≤ n := by rw [← pow_mul]; exact h
    have hl2_le : l ^ 2 ≤ n := (Nat.le_self_pow (by decide : 16 ≠ 0) (l ^ 2)).trans hl2_16
    have hl2_mem : l ^ 2 ∈ ({1, p₁, p₂} : Finset ℕ) :=
      hsig ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_pow 2 l hl.pos, hl2_le⟩, hl2_16, hl2_dvd⟩
    simp only [mem_insert, mem_singleton] at hl2_mem
    have hnot_pr : ¬ (l ^ 2).Prime := fun h => by
      have heq := (Nat.prime_dvd_prime_iff_eq hl h).mp (dvd_pow_self l (by decide : 2 ≠ 0))
      have h2 := hl.two_le
      nlinarith
    rcases hl2_mem with h1 | h2 | h3
    · have : 4 ≤ l ^ 2 := by have := hl.two_le; nlinarith
      omega
    · exact hnot_pr (h2 ▸ hp₁)
    · exact hnot_pr (h3 ▸ hp₂)
  have hlcm_dvd_a : ∀ z ∈ (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ a),
      z ∣ ((Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ a)).lcm id :=
    fun z hz => Finset.dvd_lcm hz
  have hlcm_dvd_b : ∀ z ∈ (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ b),
      z ∣ ((Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ b)).lcm id :=
    fun z hz => Finset.dvd_lcm hz
  have hcn_u : Nat.Coprime n u :=
    hcop_n.coprime_dvd_right ((hlcm_dvd_a u hu_mem).trans (dvd_mul_right _ _))
  have hcn_v : Nat.Coprime n v :=
    hcop_n.coprime_dvd_right ((hlcm_dvd_a v hv_mem).trans (dvd_mul_right _ _))
  have hcn_r : Nat.Coprime n r :=
    hcop_n.coprime_dvd_right ((hlcm_dvd_b r hr_mem).trans (dvd_mul_left _ _))
  have hcn_s : Nat.Coprime n s :=
    hcop_n.coprime_dvd_right ((hlcm_dvd_b s hs_mem).trans (dvd_mul_left _ _))
  exact ⟨hu3, hv3, hr3, hs3, huva, hrsb, huv8, hrs8,
    hrough hu hv huv huva ha_le hsig_a,
    hrough hr hs hrs hrsb hb_le hsig_b,
    hcn_u, hcn_v, hcn_r, hcn_s⟩

lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha : 1 ≤ f a := h a (mem_insert_self a t)
    have ht : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => h i (mem_insert_of_mem hi)
    nlinarith

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := h0 a (mem_insert_self a t)
    have hale : f a ≤ g a := hle a (mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have htle : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => hle i (mem_insert_of_mem hi))
    exact mul_le_mul hale htle ht0 (ha0.trans hale)

lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => zero_le_one.trans (h1 i (hst hi))
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := real_one_le_prod _ _ fun i hi => h1 i (mem_sdiff.mp hi).1
  nlinarith

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [mem_union, mem_filter]; by_cases h : p x <;> simp [h]
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma B1_prod_bound (D u v r s a b : ℕ)
    (_hu : 3 ≤ u) (_hv : 3 ≤ v) (_hr : 3 ≤ r) (_hs : 3 ≤ s)
    (hsub : (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a * b)) ⊆ {2, u, v, r, s}) :
    (∏ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a * b)),
      (p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ 103 := by
  let B := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a * b))
  have hB_ge : ∀ p ∈ B, (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.one_lt
    rw [one_le_div (by linarith)]; linarith
  have hB_le : ∏ p ∈ B, (p : ℝ) / ((p : ℝ) - 1) ≤ (81 : ℝ) / 8 := by
    let B' := B.erase 2
    have hsplit : ∏ p ∈ B, (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * ∏ p ∈ B', (p : ℝ) / ((p : ℝ) - 1) := by
      by_cases h2 : 2 ∈ B
      · rw [← Finset.mul_prod_erase B _ h2]
        have h2v : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
        rw [h2v]
      · have : B' = B := Finset.erase_eq_of_notMem h2
        rw [this]
        have hpos : 0 ≤ ∏ p ∈ B, (p : ℝ) / ((p : ℝ) - 1) :=
          Finset.prod_nonneg fun p hp => (zero_le_one.trans (hB_ge p hp))
        linarith
    have hB'_sub : B' ⊆ {u, v, r, s} := by
      intro p hp
      have hp2 : p ≠ 2 := (mem_erase.mp hp).1
      have hp5 := hsub (mem_erase.mp hp).2
      simp only [mem_insert, mem_singleton] at hp5 ⊢
      rcases hp5 with h | h | h | h | h
      · exact (hp2 h).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hB'_card : B'.card ≤ 4 := (Finset.card_le_card hB'_sub).trans (by
      have h1 := Finset.card_insert_le u ({v, r, s} : Finset ℕ)
      have h2 := Finset.card_insert_le v ({r, s} : Finset ℕ)
      have h3 := Finset.card_insert_le r ({s} : Finset ℕ)
      simp at h1 h2 h3; omega)
    have hB'_each : ∀ p ∈ B', (p : ℝ) / ((p : ℝ) - 1) ≤ (3 : ℝ) / 2 := by
      intro p hp
      have hpp : p.Prime := (mem_filter.mp (mem_erase.mp hp).2).2.1
      have hp2 : p ≠ 2 := (mem_erase.mp hp).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; omega)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hB'_prod : ∏ p ∈ B', (p : ℝ) / ((p : ℝ) - 1) ≤ ((3 : ℝ) / 2) ^ 4 := by
      calc ∏ p ∈ B', (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ _p ∈ B', ((3 : ℝ) / 2) :=
            real_prod_le_prod B' _ _ (fun p hp => zero_le_one.trans (hB_ge p (mem_erase.mp hp).2)) hB'_each
        _ = ((3 : ℝ) / 2) ^ B'.card := Finset.prod_const _
        _ ≤ ((3 : ℝ) / 2) ^ 4 := pow_le_pow_right₀ (by norm_num) hB'_card
    linarith [hsplit, show 2 * ((3 : ℝ) / 2) ^ 4 = 81 / 8 by norm_num]
  have hpos : 0 ≤ ∏ p ∈ B, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (hB_ge p hp)
  have hsq : (∏ p ∈ B, (p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ ((81 : ℝ) / 8) ^ 2 :=
    pow_le_pow_left₀ hpos hB_le 2
  linarith [show ((81 : ℝ) / 8) ^ 2 ≤ 103 by norm_num]

lemma B2_prod_le_sigma (n D T ab : ℕ) (hDT : D ≤ T) :
    ∏ p ∈ ((Finset.Icc 3 D).filter (fun p => p.Prime ∧ ¬ p ∣ ab)).filter (fun p => p ∣ n),
      (p : ℝ) / ((p : ℝ) - 1) ≤
    ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
      ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
  let S₁ := ((Finset.Icc 3 D).filter (fun p => p.Prime ∧ ¬ p ∣ ab)).filter (fun p => p ∣ n)
  let S₂ := (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n)
  have hsub : S₁ ⊆ S₂ := by
    intro p hp
    obtain ⟨hp1, hpn⟩ := mem_filter.mp hp
    obtain ⟨hpI, hpp, _⟩ := mem_filter.mp hp1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1, (mem_Icc.mp hpI).2.trans hDT⟩, hpp, hpn⟩
  have hle_each : ∀ p ∈ S₁, (p : ℝ) / ((p : ℝ) - 1) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hge1 : ∀ l ∈ S₂, (1 : ℝ) ≤ ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
    intro l hl
    have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hl).1).1
    rw [one_le_div (by linarith)]; linarith
  calc ∏ p ∈ S₁, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ p ∈ S₁, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        real_prod_le_prod S₁ _ _ (fun p hp => by
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
          exact div_nonneg (by positivity) (by linarith)) hle_each
    _ ≤ ∏ l ∈ S₂, ((l : ℝ) - 1) / ((l : ℝ) - 2) :=
        real_prod_le_prod_of_subset hsub _ hge1

lemma eventually_ep03_params :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let L : ℝ := 1 + Real.log (n : ℝ)
      let D := ((Finset.Icc 1 n).filter (fun j => j ^ 32 ≤ n)).card
      0 < L ∧
      L / 64 ≤ Real.log ((D : ℝ) + 1) ∧
      L / 128 ≤ Real.log ((Nat.sqrt D : ℝ) + 1) ∧
      (2 ^ 31 : ℝ) * 2 * L ^ 4 ≤ (n : ℝ) ^ (1 / 32 : ℝ) ∧
      (D : ℝ) ^ 2 * L ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 ∧
      (D : ℝ) ^ 4 * L ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 ∧
      ((Nat.log 2 n : ℝ) + 1) ≤ 3 * L := by
  have hlog_o : ∀ r : ℝ, 0 < r → (fun n : ℕ => 1 + Real.log (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ r) := by
    intro r hr
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ r) :=
      isLittleO_log_rpow_atTop hr
    have h2 : (fun x : ℝ => (1 : ℝ)) =o[atTop] (fun x : ℝ => x ^ r) := by
      rw [Asymptotics.isLittleO_const_left]
      right
      exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)
    exact (h2.add h1).comp_tendsto tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  have hev2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ 64 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hev3 : ∀ᶠ n : ℕ in atTop, (2 ^ 31 : ℝ) * 2 * (1 + Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
    have h := ((hlog_o (1 / 200) (by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2 ^ 32 : ℝ) ^ 100))] with n hn hnbig
    have hn1 : (1 : ℝ) ≤ n := by linarith [show (1 : ℝ) ≤ (2 ^ 32 : ℝ) ^ 100 by norm_num]
    have hLnn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
    have hn_pos : (0 : ℝ) < n := by linarith
    have hL_le : 1 + Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLnn,
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul] at hn
      exact hn
    have hpow4 : (1 + Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (1 / 50 : ℝ) := by
      calc (1 + Real.log (n : ℝ)) ^ 4 ≤ ((n : ℝ) ^ (1 / 200 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ hLnn hL_le 4
        _ = (n : ℝ) ^ ((1 / 200 : ℝ) * (4 : ℕ)) := (Real.rpow_mul_natCast hn_pos.le _ _).symm
        _ = (n : ℝ) ^ (1 / 50 : ℝ) := by norm_num
    have hconst : (2 ^ 31 : ℝ) * 2 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
      have heq1 : ((2 ^ 32 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) = (2 ^ 32 : ℝ) := by
        rw [← Real.rpow_natCast (2 ^ 32 : ℝ) 100, ← Real.rpow_mul (by positivity)]
        norm_num
      calc (2 ^ 31 : ℝ) * 2 = (2 ^ 32 : ℝ) := by norm_num
        _ = ((2 ^ 32 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := heq1.symm
        _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hnbig (by norm_num)
    calc (2 ^ 31 : ℝ) * 2 * (1 + Real.log (n : ℝ)) ^ 4
        ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (1 / 50 : ℝ) :=
          mul_le_mul hconst hpow4 (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 / 100 : ℝ) + (1 / 50 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hev4 : ∀ᶠ n : ℕ in atTop, 2 * (1 + Real.log (n : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := (hlog_o (1 / 16) (by norm_num)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h, hev1] with n hn hn4
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hLnn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLnn,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hn
    linarith
  have hev5 : ∀ᶠ n : ℕ in atTop, (1 + Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (5 / 24 : ℝ) := by
    have h := (hlog_o (5 / 48) (by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, hev1] with n hn hn4
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hLnn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLnn,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hn
    calc (1 + Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (5 / 48 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hLnn hn 2
      _ = (n : ℝ) ^ ((5 / 48 : ℝ) * (2 : ℕ)) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ = (n : ℝ) ^ (5 / 24 : ℝ) := by norm_num
  have hev6 : ∀ᶠ n : ℕ in atTop, Real.exp 16 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hev6)))))
  refine ⟨max N 4, le_max_right N 4, fun n hn => ?_⟩
  obtain ⟨hn4, hn264, h3, h4, h5, h6⟩ := hN n ((le_max_left N 4).trans hn)
  intro L D
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_ge16 : (16 : ℝ) ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 16) h6
    rwa [Real.log_exp] at this
  have hLpos : 0 < L := by unfold L; linarith
  obtain ⟨hD1, hD32, hDnext⟩ := sig_card_root_bounds n (by omega) 32 (by decide)
  have hDr : (D : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
    have h1 : ((D : ℝ) ^ (32 : ℕ)) ^ (1 / 32 : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD32) (by norm_num)
    rwa [← Real.rpow_natCast (D : ℝ) 32, ← Real.rpow_mul (Nat.cast_nonneg D),
      show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hDp1 : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (D : ℝ) + 1 := by
    have h1 : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (((D + 1 : ℕ) : ℝ) ^ (32 : ℕ)) ^ (1 / 32 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hDnext.le) (by norm_num)
    rw [← Real.rpow_natCast ((D + 1 : ℕ) : ℝ) 32, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = 1 by norm_num, Real.rpow_one, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hlogD : L / 64 ≤ Real.log ((D : ℝ) + 1) := by
    have h1 : Real.log ((n : ℝ) ^ (1 / 32 : ℝ)) ≤ Real.log ((D : ℝ) + 1) :=
      Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hDp1
    rw [Real.log_rpow hn_pos] at h1
    unfold L
    linarith
  have hlogSqrtD : L / 128 ≤ Real.log ((Nat.sqrt D : ℝ) + 1) := by
    have hsq : D < (Nat.sqrt D + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt D
    have hsq' : (D : ℝ) + 1 ≤ ((Nat.sqrt D : ℝ) + 1) ^ 2 := by
      have : D + 1 ≤ (Nat.sqrt D + 1) ^ 2 := hsq
      exact_mod_cast this
    have h1 : Real.log ((D : ℝ) + 1) ≤ Real.log (((Nat.sqrt D : ℝ) + 1) ^ 2) :=
      Real.log_le_log (by positivity) hsq'
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hD2L : (D : ℝ) ^ 2 * L ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 := by
    have hD2 : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
      calc (D : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDr 2
        _ = (n : ℝ) ^ ((1 / 32 : ℝ) * (2 : ℕ)) := (Real.rpow_mul_natCast hn_pos.le _ _).symm
        _ = (n : ℝ) ^ (1 / 16 : ℝ) := by norm_num
    have hL' : L ≤ (n : ℝ) ^ (1 / 16 : ℝ) / 2 := by unfold L; linarith
    calc (D : ℝ) ^ 2 * L ≤ (n : ℝ) ^ (1 / 16 : ℝ) * ((n : ℝ) ^ (1 / 16 : ℝ) / 2) :=
          mul_le_mul hD2 hL' hLpos.le (by positivity)
      _ = ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) / 2 := by ring
      _ = (n : ℝ) ^ (1 / 8 : ℝ) / 2 := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have hD4L2 : (D : ℝ) ^ 4 * L ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hD4 : (D : ℝ) ^ 4 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (D : ℝ) ^ 4 ≤ ((n : ℝ) ^ (1 / 32 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDr 4
        _ = (n : ℝ) ^ ((1 / 32 : ℝ) * (4 : ℕ)) := (Real.rpow_mul_natCast hn_pos.le _ _).symm
        _ = (n : ℝ) ^ (1 / 8 : ℝ) := by norm_num
    calc (D : ℝ) ^ 4 * L ^ 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (5 / 24 : ℝ) :=
          mul_le_mul hD4 h5 (sq_nonneg L) (by positivity)
      _ = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hn18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 := by
    have heq8 : ((2 : ℝ) ^ (64 : ℕ)) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 64, ← Real.rpow_mul (by positivity)]
      norm_num
    have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (2 : ℝ) ^ (8 : ℕ) = ((2 : ℝ) ^ (64 : ℕ)) ^ (1 / 8 : ℝ) := heq8.symm
        _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hn264 (by norm_num)
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num]
  have hlog2 : (Nat.log 2 n : ℝ) + 1 ≤ 3 * L := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h2 : (Nat.log 2 n : ℝ) * (1 / 2) ≤ Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog2_gt (Nat.cast_nonneg _)).trans h1
    unfold L
    linarith
  exact ⟨hLpos, hlogD, hlogSqrtD, h3, hD2L, hD4L2, hn18, hlog2⟩

structure Ep03Valid (n u v r s : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : Prop where
  haJ : e.1.1 ∈ Finset.Icc 1 n
  hbJ : e.1.2 ∈ Finset.Icc 1 n
  hpJ : e.2.1 ∈ Finset.Icc 1 n
  hqJ : e.2.2 ∈ Finset.Icc 1 n
  heq : e.1.1 * e.2.1 + e.1.2 * e.2.2 = n
  hp : e.2.1.Prime
  hq : e.2.2.Prime
  hpn : n < e.2.1 ^ 2
  hqn : n < e.2.2 ^ 2
  ha4 : n < e.1.1 ^ 4
  hb3 : e.1.2 ^ 3 ≤ n
  hab_lt : (e.1.1 : ℝ) < e.1.2
  hoda : Odd e.1.1
  hodb : Odd e.1.2
  hsig_a : (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ e.1.1) = {1, u, v}
  hsig_b : (Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ e.1.2) = {1, r, s}
  hcn : Nat.Coprime n
    (((Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ e.1.1)).lcm id *
     ((Finset.Icc 1 n).filter (fun d => d ^ 16 ≤ n ∧ d ∣ e.1.2)).lcm id)

lemma ep03_noncop_bound (n u v r s : ℕ) (L σ : ℝ) (F_noncop : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hn4 : 4 ≤ n) (hu : u.Prime) (hv : v.Prime) (hr : r.Prime) (hs : s.Prime)
    (huv : u < v) (hrs : r < s)
    (hL_def : L = 1 + Real.log (n : ℝ)) (hLpos : 0 < L)
    (hσ_ge1 : (1 : ℝ) ≤ σ)
    (hnoncop_asym : (2 ^ 31 : ℝ) * 2 * L ^ 4 ≤ (n : ℝ) ^ (1 / 32 : ℝ))
    (hcn_u : Nat.Coprime n u) (hcn_v : Nat.Coprime n v)
    (hcn_r : Nat.Coprime n r) (hcn_s : Nat.Coprime n s)
    (hF : ∀ e ∈ F_noncop, Ep03Valid n u v r s e ∧ ¬ Nat.Coprime e.1.1 e.1.2) :
    (F_noncop.card : ℝ) * u * v * r * s * L ^ 2 ≤ σ * n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have huv_pos : 0 < u * v := Nat.mul_pos hu.pos hv.pos
  have hrs_pos : 0 < r * s := Nat.mul_pos hr.pos hs.pos
  let G_set := n.divisors.filter (fun g => ∀ l : ℕ, l.Prime → l ∣ g → n < l ^ 32)
  have hG_card : (G_set.card : ℝ) ≤ (2 ^ 31 : ℝ) := by
    exact_mod_cast big_divisors_card_le n (by omega)
  let G_big := G_set.filter (fun g => 1 < g)
  have hG_big_card : (G_big.card : ℝ) ≤ (2 ^ 31 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hG_card
  let key : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × (ℕ × ℕ) := fun e =>
    let g := Nat.gcd e.1.1 e.1.2
    (g, (e.1.1 / (u * v * g), e.1.2 / (r * s * g)))
  let Target := G_big ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n)
  have hmaps : ∀ e ∈ F_noncop, key e ∈ Target := by
    intro e he
    obtain ⟨ep, hncop⟩ := hF e he
    obtain ⟨_, _, _, _, huva, hrsb, _, _, hra', _, _, _, _, _⟩ :=
      elem_structural ep.hoda ep.hodb hu hv hr hs huv hrs ep.hsig_a ep.hsig_b ep.hcn
        (mem_Icc.mp ep.haJ).2 (mem_Icc.mp ep.hbJ).2
    let g := Nat.gcd e.1.1 e.1.2
    have hg_gt1 : 1 < g := by
      have hpos : 0 < g := Nat.gcd_pos_of_pos_left e.1.2 (mem_Icc.mp ep.haJ).1
      have hne1 : g ≠ 1 := hncop
      omega
    have hgn : g ∣ n := by
      rw [← ep.heq]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have hg_cop_uv : Nat.Coprime g (u * v) := (hcn_u.mul_right hcn_v).coprime_dvd_left hgn
    have hg_cop_rs : Nat.Coprime g (r * s) := (hcn_r.mul_right hcn_s).coprime_dvd_left hgn
    have hga' : g ∣ e.1.1 / (u * v) := by
      have h1 : g ∣ u * v * (e.1.1 / (u * v)) := by rw [Nat.mul_div_cancel' huva]; exact Nat.gcd_dvd_left _ _
      exact hg_cop_uv.dvd_of_dvd_mul_left h1
    have hg_big : g ∈ G_big := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgn, by omega⟩, ?_⟩, hg_gt1⟩
      intro l hl hlg
      exact hra' l hl (hlg.trans hga')
    have huvg_dvd : u * v * g ∣ e.1.1 :=
      hg_cop_uv.symm.mul_dvd_of_dvd_of_dvd huva (Nat.gcd_dvd_left _ _)
    have hrsg_dvd : r * s * g ∣ e.1.2 :=
      hg_cop_rs.symm.mul_dvd_of_dvd_of_dvd hrsb (Nat.gcd_dvd_right _ _)
    have ha''_pos : 1 ≤ e.1.1 / (u * v * g) :=
      Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp ep.haJ).1 huvg_dvd) (Nat.mul_pos huv_pos (by omega))
    have hb''_pos : 1 ≤ e.1.2 / (r * s * g) :=
      Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp ep.hbJ).1 hrsg_dvd) (Nat.mul_pos hrs_pos (by omega))
    exact mem_product.mpr ⟨hg_big, mem_product.mpr ⟨
      mem_Icc.mpr ⟨ha''_pos, (Nat.div_le_self _ _).trans (mem_Icc.mp ep.haJ).2⟩,
      mem_Icc.mpr ⟨hb''_pos, (Nat.div_le_self _ _).trans (mem_Icc.mp ep.hbJ).2⟩⟩⟩
  have hfib_le : ∀ z ∈ Target,
      ((F_noncop.filter (fun e => key e = z)).card : ℝ) ≤
        2 * (n : ℝ) / ((u : ℝ) * v * r * s * z.1 * z.2.1 * z.2.2) := by
    rintro ⟨g, a'', b''⟩ hz
    by_cases hfe : (F_noncop.filter (fun e => key e = (g, (a'', b'')))) = ∅
    · rw [hfe, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨e₁, he₁⟩ := Finset.nonempty_iff_ne_empty.mpr hfe
    have ep₁ := (hF e₁ (mem_filter.mp he₁).1).1
    let a_fix := u * v * g * a''
    let b_fix := r * s * g * b''
    have hfix : ∀ e ∈ F_noncop.filter (fun e => key e = (g, (a'', b''))),
        e.1.1 = a_fix ∧ e.1.2 = b_fix ∧ Nat.gcd a_fix b_fix = g ∧
        e.2.1 ∈ Finset.Icc 1 n ∧ e.2.2 ∈ Finset.Icc 1 n ∧ a_fix * e.2.1 + b_fix * e.2.2 = n := by
      intro e he
      obtain ⟨he_nc, hke⟩ := mem_filter.mp he
      have ep := (hF e he_nc).1
      obtain ⟨_, _, _, _, huva, hrsb, _, _, _, _, _, _, _, _⟩ :=
        elem_structural ep.hoda ep.hodb hu hv hr hs huv hrs ep.hsig_a ep.hsig_b ep.hcn
          (mem_Icc.mp ep.haJ).2 (mem_Icc.mp ep.hbJ).2
      have hg_eq : Nat.gcd e.1.1 e.1.2 = g := (Prod.mk.inj hke).1
      have ha''_eq : e.1.1 / (u * v * g) = a'' := by
        have h1 : e.1.1 / (u * v * Nat.gcd e.1.1 e.1.2) = a'' := (Prod.mk.inj (Prod.mk.inj hke).2).1
        rwa [hg_eq] at h1
      have hb''_eq : e.1.2 / (r * s * g) = b'' := by
        have h1 : e.1.2 / (r * s * Nat.gcd e.1.1 e.1.2) = b'' := (Prod.mk.inj (Prod.mk.inj hke).2).2
        rwa [hg_eq] at h1
      have hgn : g ∣ n := by
        rw [← ep.heq, ← hg_eq]
        exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      have huvg : u * v * g ∣ e.1.1 :=
        ((hcn_u.mul_right hcn_v).coprime_dvd_left hgn).symm.mul_dvd_of_dvd_of_dvd huva
          (hg_eq ▸ Nat.gcd_dvd_left _ _)
      have hrsg : r * s * g ∣ e.1.2 :=
        ((hcn_r.mul_right hcn_s).coprime_dvd_left hgn).symm.mul_dvd_of_dvd_of_dvd hrsb
          (hg_eq ▸ Nat.gcd_dvd_right _ _)
      have ha_eq : e.1.1 = a_fix := by unfold a_fix; rw [← ha''_eq, Nat.mul_div_cancel' huvg]
      have hb_eq : e.1.2 = b_fix := by unfold b_fix; rw [← hb''_eq, Nat.mul_div_cancel' hrsg]
      exact ⟨ha_eq, hb_eq, by rw [← ha_eq, ← hb_eq, hg_eq], ep.hpJ, ep.hqJ,
        by rw [← ha_eq, ← hb_eq]; exact ep.heq⟩
    have hf1 := hfix e₁ he₁
    have ha_fix_pos : 1 ≤ a_fix := by rw [← hf1.1]; exact (mem_Icc.mp ep₁.haJ).1
    have hb_fix_pos : 1 ≤ b_fix := by rw [← hf1.2.1]; exact (mem_Icc.mp ep₁.hbJ).1
    have hab_le_n : a_fix * b_fix ≤ n := by
      have ha_lt_b : a_fix < b_fix := by
        have : (a_fix : ℝ) < b_fix := by rw [← hf1.1, ← hf1.2.1]; exact ep₁.hab_lt
        exact_mod_cast this
      have hb3 : b_fix ^ 3 ≤ n := by rw [← hf1.2.1]; exact ep₁.hb3
      have h1 : a_fix * b_fix ≤ b_fix * b_fix := Nat.mul_le_mul_right b_fix ha_lt_b.le
      have h2 : b_fix * b_fix ≤ b_fix * b_fix * b_fix := Nat.le_mul_of_pos_right _ hb_fix_pos
      exact (h1.trans h2).trans (by simpa [pow_succ, pow_zero, one_mul] using hb3)
    have hcard_inj : (F_noncop.filter (fun e => key e = (g, (a'', b'')))).card ≤
        ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq => a_fix * pq.1 + b_fix * pq.2 = n)).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.2) ?_ ?_
      · intro e he
        have hfe' := hfix e (Finset.mem_coe.mp he)
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hfe'.2.2.2.1, hfe'.2.2.2.2.1⟩, hfe'.2.2.2.2.2⟩)
      · intro x hx y hy hxy
        have hfx := hfix x (Finset.mem_coe.mp hx)
        have hfy := hfix y (Finset.mem_coe.mp hy)
        exact Prod.ext (Prod.ext (hfx.1.trans hfy.1.symm) (hfx.2.1.trans hfy.2.1.symm)) hxy
    have htriv := trivi_linear_solutions_bound n a_fix b_fix ha_fix_pos hb_fix_pos
    rw [hf1.2.2.1] at htriv
    have hle_nat : (F_noncop.filter (fun e => key e = (g, (a'', b'')))).card ≤ g * n / (a_fix * b_fix) + 1 :=
      hcard_inj.trans htriv
    have hdiv_le : ((g * n / (a_fix * b_fix) : ℕ) : ℝ) ≤ (g : ℝ) * n / ((a_fix : ℝ) * b_fix) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (g * n) (a_fix * b_fix)
    have hone_le : (1 : ℝ) ≤ (g : ℝ) * n / ((a_fix : ℝ) * b_fix) := by
      rw [one_le_div (by positivity)]
      have hg1 : 1 ≤ g := by have := (mem_filter.mp (mem_product.mp hz).1).2; omega
      have : a_fix * b_fix ≤ g * n := hab_le_n.trans (Nat.le_mul_of_pos_left n hg1)
      exact_mod_cast this
    have hsimp : 2 * ((g : ℝ) * n / ((a_fix : ℝ) * b_fix)) =
        2 * (n : ℝ) / ((u : ℝ) * v * r * s * g * a'' * b'') := by
      have hg0 : (g : ℝ) ≠ 0 := by
        have := (mem_filter.mp (mem_product.mp hz).1).2; exact_mod_cast (show g ≠ 0 by omega)
      unfold a_fix b_fix
      push_cast
      field_simp [hg0]
    calc ((F_noncop.filter (fun e => key e = (g, (a'', b'')))).card : ℝ)
        ≤ ((g * n / (a_fix * b_fix) : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      _ ≤ 2 * ((g : ℝ) * n / ((a_fix : ℝ) * b_fix)) := by linarith
      _ = 2 * (n : ℝ) / ((u : ℝ) * v * r * s * g * a'' * b'') := hsimp
  have hsum_nc : (F_noncop.card : ℝ) ≤
      2 * (n : ℝ) / ((u : ℝ) * v * r * s) *
      (∑ g ∈ G_big, (1 : ℝ) / g) * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) ^ 2 := by
    have hfib_sum : (F_noncop.card : ℝ) =
        ∑ z ∈ Target, ((F_noncop.filter (fun e => key e = z)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_congr rfl fun z _ => (Finset.card_eq_sum_ones _).symm
    rw [hfib_sum]
    calc ∑ z ∈ Target, ((F_noncop.filter (fun e => key e = z)).card : ℝ)
        ≤ ∑ z ∈ Target, 2 * (n : ℝ) / ((u : ℝ) * v * r * s * z.1 * z.2.1 * z.2.2) :=
          Finset.sum_le_sum hfib_le
      _ = 2 * (n : ℝ) / ((u : ℝ) * v * r * s) *
          (∑ g ∈ G_big, (1 : ℝ) / g) * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) ^ 2 := by
          have hterm : ∀ z ∈ Target,
              2 * (n : ℝ) / ((u : ℝ) * v * r * s * z.1 * z.2.1 * z.2.2) =
              (2 * (n : ℝ) / ((u : ℝ) * v * r * s)) * ((1 : ℝ) / z.1 * ((1 : ℝ) / z.2.1 * ((1 : ℝ) / z.2.2))) := by
            intro z _; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          unfold Target
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum, Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum, ← sq]
          ring
  have hG_inv_sum : ∑ g ∈ G_big, (1 : ℝ) / g ≤ (2 ^ 31 : ℝ) / (n : ℝ) ^ (1 / 32 : ℝ) := by
    have heach : ∀ g ∈ G_big, (1 : ℝ) / g ≤ 1 / (n : ℝ) ^ (1 / 32 : ℝ) := by
      intro g hg
      obtain ⟨hgS, hg1⟩ := mem_filter.mp hg
      obtain ⟨_, hbig⟩ := mem_filter.mp hgS
      obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
      have hlt : n < l ^ 32 := hbig l hl hlg
      have hg32 : (n : ℝ) ≤ (g : ℝ) ^ (32 : ℕ) := by
        have : n ≤ g ^ 32 := hlt.le.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hlg) 32)
        exact_mod_cast this
      have hgn : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (g : ℝ) := by
        have h1 := Real.rpow_le_rpow hn_pos.le hg32 (by norm_num : (0 : ℝ) ≤ 1 / 32)
        rwa [← Real.rpow_natCast (g : ℝ) 32, ← Real.rpow_mul (Nat.cast_nonneg g),
          show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hgn
    calc ∑ g ∈ G_big, (1 : ℝ) / g
        ≤ ∑ _g ∈ G_big, (1 / (n : ℝ) ^ (1 / 32 : ℝ)) := Finset.sum_le_sum heach
      _ = (G_big.card : ℝ) / (n : ℝ) ^ (1 / 32 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (2 ^ 31 : ℝ) / (n : ℝ) ^ (1 / 32 : ℝ) :=
          div_le_div_of_nonneg_right hG_big_card (Real.rpow_nonneg hn_pos.le _)
  have hharm_le : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ L := by
    rw [hL_def]; exact harmonic_upper n (by omega)
  have hharm_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := Finset.sum_nonneg fun _ _ => by positivity
  have hFnc_step : (F_noncop.card : ℝ) * u * v * r * s * L ^ 2 ≤
      ((2 ^ 31 : ℝ) * 2 * L ^ 4 / (n : ℝ) ^ (1 / 32 : ℝ)) * n := by
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu.pos
    have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.pos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs.pos
    have h1 : (F_noncop.card : ℝ) ≤
        (2 * (n : ℝ) / ((u : ℝ) * v * r * s)) * ((2 ^ 31 : ℝ) / (n : ℝ) ^ (1 / 32 : ℝ)) * L ^ 2 := by
      refine hsum_nc.trans ?_
      have hmul1 : (2 * (n : ℝ) / ((u : ℝ) * v * r * s)) * (∑ g ∈ G_big, (1 : ℝ) / g) ≤
          (2 * (n : ℝ) / ((u : ℝ) * v * r * s)) * ((2 ^ 31 : ℝ) / (n : ℝ) ^ (1 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left hG_inv_sum (by positivity)
      exact mul_le_mul hmul1 (pow_le_pow_left₀ hharm_nn hharm_le 2) (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (u : ℝ) * v * r * s * L ^ 2)
    have h3 : (2 * (n : ℝ) / ((u : ℝ) * v * r * s)) * ((2 ^ 31 : ℝ) / (n : ℝ) ^ (1 / 32 : ℝ)) * L ^ 2 *
        ((u : ℝ) * v * r * s * L ^ 2) =
        ((2 ^ 31 : ℝ) * 2 * L ^ 4 / (n : ℝ) ^ (1 / 32 : ℝ)) * n := by
      have hn32 : (n : ℝ) ^ (1 / 32 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hu0.ne', hv0.ne', hr0.ne', hs0.ne', hn32]
    rw [h3] at h2
    linarith [show (F_noncop.card : ℝ) * u * v * r * s * L ^ 2 =
      (F_noncop.card : ℝ) * ((u : ℝ) * v * r * s * L ^ 2) by ring]
  have hfrac_le1 : (2 ^ 31 : ℝ) * 2 * L ^ 4 / (n : ℝ) ^ (1 / 32 : ℝ) ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr hnoncop_asym
  calc (F_noncop.card : ℝ) * u * v * r * s * L ^ 2
      ≤ ((2 ^ 31 : ℝ) * 2 * L ^ 4 / (n : ℝ) ^ (1 / 32 : ℝ)) * n := hFnc_step
    _ ≤ 1 * n := mul_le_mul_of_nonneg_right hfrac_le1 hn_pos.le
    _ ≤ σ * n := by nlinarith

lemma ep03_dyadic_rough_bound (n p₁ p₂ i D : ℕ) (L : ℝ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hD1 : 1 ≤ D) (hLpos : 0 < L)
    (hlogD : L / 64 ≤ Real.log ((D : ℝ) + 1))
    (hD2L : (D : ℝ) ^ 2 * L ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hn18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2)
    (h2i_uv : (n : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ)) :
    (((Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).filter
      (fun x => ∀ p ∈ (Finset.Icc 1 D).filter Nat.Prime, ¬ p ∣ x)).card : ℝ) ≤
      193 * (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) := by
  have hp_pos : 0 < p₁ * p₂ := Nat.mul_pos hp₁ hp₂
  have hr1 := rough_interval_bound (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂)) D hD1
  have hlen : ((Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).card : ℝ) ≤
      3 * ((2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ)) := by
    have hnat_len : (Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).card ≤
        2 ^ (i + 1) / (p₁ * p₂) - 2 ^ i / (p₁ * p₂) + 1 := by
      rw [Nat.card_Icc]; omega
    have hdiff_r : ((2 ^ (i + 1) / (p₁ * p₂) - 2 ^ i / (p₁ * p₂) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ) + 1 := by
      have hsub_le : 2 ^ (i + 1) / (p₁ * p₂) ≤ 2 ^ i / (p₁ * p₂) + 2 ^ i / (p₁ * p₂) + 1 := by
        have h1 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ', two_mul]
        have h2 := Nat.div_add_mod (2 ^ i) (p₁ * p₂)
        have h3 := Nat.mod_lt (2 ^ i) hp_pos
        have h4 : (2 ^ i + 2 ^ i) < (2 ^ i / (p₁ * p₂) + 2 ^ i / (p₁ * p₂) + 2) * (p₁ * p₂) := by
          nlinarith
        have h5 : (2 ^ i + 2 ^ i) / (p₁ * p₂) < 2 ^ i / (p₁ * p₂) + 2 ^ i / (p₁ * p₂) + 2 :=
          (Nat.div_lt_iff_lt_mul hp_pos).mpr h4
        rw [h1]; omega
      have hsub' : 2 ^ (i + 1) / (p₁ * p₂) - 2 ^ i / (p₁ * p₂) ≤ 2 ^ i / (p₁ * p₂) + 1 :=
        Nat.sub_le_of_le_add (by linarith [hsub_le])
      have hdiv_le : ((2 ^ i / (p₁ * p₂) : ℕ) : ℝ) ≤ (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hp_pos)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ i) (p₁ * p₂)
      calc ((2 ^ (i + 1) / (p₁ * p₂) - 2 ^ i / (p₁ * p₂) : ℕ) : ℝ)
          ≤ ((2 ^ i / (p₁ * p₂) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub'
        _ ≤ (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ) + 1 := by linarith
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ) := hn18.trans h2i_uv
    calc ((Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).card : ℝ)
        ≤ ((2 ^ (i + 1) / (p₁ * p₂) - 2 ^ i / (p₁ * p₂) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat_len
      _ ≤ (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ) + 2 := by linarith
      _ ≤ 3 * ((2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ)) := by linarith
  have hD2_le : (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) := by
    have h1 : (D : ℝ) ^ 2 * L ≤ (2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ) := hD2L.trans h2i_uv
    rw [le_div_iff₀ (by positivity)]
    have h2 := (le_div_iff₀ (by exact_mod_cast hp_pos : (0 : ℝ) < (p₁ * p₂ : ℕ))).mp h1
    push_cast at h2
    linarith
  have hlog_step : 3 * ((2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ)) / Real.log ((D : ℝ) + 1) ≤
      192 * (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) := by
    have h1 : 3 * ((2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ)) / Real.log ((D : ℝ) + 1) ≤
        3 * ((2 : ℝ) ^ i / ((p₁ * p₂ : ℕ) : ℝ)) / (L / 64) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogD
    refine h1.trans_eq ?_
    push_cast
    have hp0 : (p₁ : ℝ) * p₂ ≠ 0 := by positivity
    field_simp [hp0, hLpos.ne']
    ring
  have hmain1 : ((Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).card : ℝ) /
      Real.log ((D : ℝ) + 1) ≤ 192 * (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) :=
    (div_le_div_of_nonneg_right hlen (by linarith)).trans hlog_step
  calc (((Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).filter
        (fun x => ∀ p ∈ (Finset.Icc 1 D).filter Nat.Prime, ¬ p ∣ x)).card : ℝ)
      ≤ ((Finset.Icc (2 ^ i / (p₁ * p₂)) (2 ^ (i + 1) / (p₁ * p₂))).card : ℝ) /
          Real.log ((D : ℝ) + 1) + (D : ℝ) ^ 2 := hr1
    _ ≤ 192 * (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) + (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) := by linarith
    _ = 193 * (2 : ℝ) ^ i / ((p₁ : ℝ) * p₂ * L) := by ring

lemma ep03_cop_box_bound (n u v r s D T i j : ℕ) (L σ : ℝ)
    (F_ij : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hn4 : 4 ≤ n) (hu : u.Prime) (hv : v.Prime) (hr : r.Prime) (hs : s.Prime)
    (huv : u < v) (hrs : r < s)
    (hu3 : 3 ≤ u) (hv3 : 3 ≤ v) (hr3 : 3 ≤ r) (hs3 : 3 ≤ s)
    (huv8 : (u * v) ^ 8 ≤ n) (hrs8 : (r * s) ^ 8 ≤ n)
    (hD1 : 1 ≤ D) (hD32 : D ^ 32 ≤ n) (hDT : D ≤ T)
    (hLpos : 0 < L) (hlogD : L / 64 ≤ Real.log ((D : ℝ) + 1))
    (hlogSqrtD : L / 128 ≤ Real.log ((Nat.sqrt D : ℝ) + 1))
    (hD2L : (D : ℝ) ^ 2 * L ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hD4L2 : (D : ℝ) ^ 4 * L ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hn18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hσ_ge1 : (1 : ℝ) ≤ σ)
    (hσ_eq : σ = ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n), ((l : ℝ) - 1) / ((l : ℝ) - 2))
    (hF : ∀ e ∈ F_ij, Ep03Valid n u v r s e ∧ Nat.Coprime e.1.1 e.1.2 ∧
      Nat.log 2 e.1.1 = i ∧ Nat.log 2 e.1.2 = j) :
    (F_ij.card : ℝ) * u * v * r * s * L ^ 4 ≤ (10 : ℝ) ^ 12 * σ * n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hσ_pos : 0 < σ := by linarith
  have huv_pos : 0 < u * v := Nat.mul_pos hu.pos hv.pos
  have hrs_pos : 0 < r * s := Nat.mul_pos hr.pos hs.pos
  have hD2n : D ^ 2 ≤ n := (Nat.pow_le_pow_right hD1 (by decide : 2 ≤ 32)).trans hD32
  by_cases hfe : F_ij = ∅
  · rw [hfe, Finset.card_empty, Nat.cast_zero]; simp only [zero_mul]; positivity
  obtain ⟨e₁, he₁⟩ := Finset.nonempty_iff_ne_empty.mpr hfe
  obtain ⟨ep₁, _, hlog_i, hlog_j⟩ := hF e₁ he₁
  have ha1_hi : e₁.1.1 < 2 ^ (i + 1) := hlog_i ▸ Nat.lt_pow_succ_log_self (by decide) e₁.1.1
  have hb1_hi : e₁.1.2 < 2 ^ (j + 1) := hlog_j ▸ Nat.lt_pow_succ_log_self (by decide) e₁.1.2
  have h2i_lb : (n : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (2 : ℝ) ^ i := by
    have h1 : (n : ℝ) ≤ (2 * (2 : ℝ) ^ i) ^ (4 : ℕ) := by
      have hlt : n < (2 ^ (i + 1)) ^ 4 := ep₁.ha4.trans (Nat.pow_lt_pow_left ha1_hi (by decide))
      have heq : (2 ^ (i + 1) : ℕ) = 2 * 2 ^ i := by rw [pow_succ']
      rw [heq] at hlt
      exact_mod_cast hlt.le
    have h2 := Real.rpow_le_rpow hn_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 * (2 : ℝ) ^ i) 4, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    linarith
  have h2j_lb : (n : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (2 : ℝ) ^ j := by
    have ha_lt_b : e₁.1.1 < e₁.1.2 := by exact_mod_cast ep₁.hab_lt
    have h1 : (n : ℝ) ≤ (2 * (2 : ℝ) ^ j) ^ (4 : ℕ) := by
      have hlt : n < (2 ^ (j + 1)) ^ 4 := ep₁.ha4.trans
        (Nat.pow_lt_pow_left (ha_lt_b.trans hb1_hi) (by decide))
      have heq : (2 ^ (j + 1) : ℕ) = 2 * 2 ^ j := by rw [pow_succ']
      rw [heq] at hlt
      exact_mod_cast hlt.le
    have h2 := Real.rpow_le_rpow hn_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 * (2 : ℝ) ^ j) 4, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    linarith
  have huv_r : ((u * v : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast huv8 : ((u * v : ℕ) : ℝ) ^ (8 : ℕ) ≤ n)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast ((u * v : ℕ) : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hrs_r : ((r * s : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrs8 : ((r * s : ℕ) : ℝ) ^ (8 : ℕ) ≤ n)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast ((r * s : ℕ) : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have h2i_uv : (n : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (2 : ℝ) ^ i / ((u * v : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast huv_pos)]
    calc (n : ℝ) ^ (1 / 8 : ℝ) / 2 * ((u * v : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left huv_r (by positivity)
      _ = (n : ℝ) ^ (1 / 4 : ℝ) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (2 : ℝ) ^ i := h2i_lb
  have h2j_rs : (n : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (2 : ℝ) ^ j / ((r * s : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hrs_pos)]
    calc (n : ℝ) ^ (1 / 8 : ℝ) / 2 * ((r * s : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hrs_r (by positivity)
      _ = (n : ℝ) ^ (1 / 4 : ℝ) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ (2 : ℝ) ^ j := h2j_lb
  let A' := (Finset.Icc (2 ^ i / (u * v)) (2 ^ (i + 1) / (u * v))).filter
    (fun x => ∀ p ∈ (Finset.Icc 1 D).filter Nat.Prime, ¬ p ∣ x)
  let B' := (Finset.Icc (2 ^ j / (r * s)) (2 ^ (j + 1) / (r * s))).filter
    (fun x => ∀ p ∈ (Finset.Icc 1 D).filter Nat.Prime, ¬ p ∣ x)
  have hA'_bound : (A'.card : ℝ) ≤ 193 * (2 : ℝ) ^ i / ((u : ℝ) * v * L) := by
    convert ep03_dyadic_rough_bound n u v i D L hu.pos hv.pos hD1 hLpos hlogD hD2L hn18 h2i_uv
  have hB'_bound : (B'.card : ℝ) ≤ 193 * (2 : ℝ) ^ j / ((r : ℝ) * s * L) := by
    convert ep03_dyadic_rough_bound n r s j D L hr.pos hs.pos hD1 hLpos hlogD hD2L hn18 h2j_rs
  let abKey : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun e => (e.1.1 / (u * v), e.1.2 / (r * s))
  have hmaps_ij : ∀ e ∈ F_ij, abKey e ∈ A' ×ˢ B' := by
    intro e he
    obtain ⟨ep, _, hli, hlj⟩ := hF e he
    obtain ⟨_, _, _, _, _, _, _, _, hra', hrb', _, _, _, _⟩ :=
      elem_structural ep.hoda ep.hodb hu hv hr hs huv hrs ep.hsig_a ep.hsig_b ep.hcn
        (mem_Icc.mp ep.haJ).2 (mem_Icc.mp ep.hbJ).2
    have ha_lo : 2 ^ i ≤ e.1.1 := hli ▸ Nat.pow_log_le_self 2 (by have := (mem_Icc.mp ep.haJ).1; omega)
    have ha_hi : e.1.1 ≤ 2 ^ (i + 1) := (hli ▸ Nat.lt_pow_succ_log_self (by decide) e.1.1).le
    have hb_lo : 2 ^ j ≤ e.1.2 := hlj ▸ Nat.pow_log_le_self 2 (by have := (mem_Icc.mp ep.hbJ).1; omega)
    have hb_hi : e.1.2 ≤ 2 ^ (j + 1) := (hlj ▸ Nat.lt_pow_succ_log_self (by decide) e.1.2).le
    refine mem_product.mpr ⟨?_, ?_⟩
    · rw [@Finset.mem_filter]
      refine ⟨mem_Icc.mpr ⟨Nat.div_le_div_right ha_lo, Nat.div_le_div_right ha_hi⟩, ?_⟩
      intro p hp hpd
      have hpp : p.Prime := (mem_filter.mp hp).2
      have hpD : p ≤ D := (mem_Icc.mp (mem_filter.mp hp).1).2
      have hp32 : p ^ 32 ≤ n := (Nat.pow_le_pow_left hpD 32).trans hD32
      have := hra' p hpp hpd
      omega
    · rw [@Finset.mem_filter]
      refine ⟨mem_Icc.mpr ⟨Nat.div_le_div_right hb_lo, Nat.div_le_div_right hb_hi⟩, ?_⟩
      intro p hp hpd
      have hpp : p.Prime := (mem_filter.mp hp).2
      have hpD : p ≤ D := (mem_Icc.mp (mem_filter.mp hp).1).2
      have hp32 : p ^ 32 ≤ n := (Nat.pow_le_pow_left hpD 32).trans hD32
      have := hrb' p hpp hpd
      omega
  have hfib_ij : ∀ z ∈ A' ×ˢ B',
      ((F_ij.filter (fun e => abKey e = z)).card : ℝ) ≤
        4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) := by
    rintro ⟨a', b'⟩ _
    by_cases hfe' : (F_ij.filter (fun e => abKey e = (a', b'))) = ∅
    · rw [hfe', Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨e₂, he₂⟩ := Finset.nonempty_iff_ne_empty.mpr hfe'
    obtain ⟨he₂_ij, hkey₂⟩ := mem_filter.mp he₂
    obtain ⟨ep₂, hcop₂, hli₂, hlj₂⟩ := hF e₂ he₂_ij
    obtain ⟨_, _, _, _, huva₂, hrsb₂, _, _, hra'₂, hrb'₂, _, _, _, _⟩ :=
      elem_structural ep₂.hoda ep₂.hodb hu hv hr hs huv hrs ep₂.hsig_a ep₂.hsig_b ep₂.hcn
        (mem_Icc.mp ep₂.haJ).2 (mem_Icc.mp ep₂.hbJ).2
    let a_fix := u * v * a'
    let b_fix := r * s * b'
    have ha_fix_eq : e₂.1.1 = a_fix := by
      unfold a_fix; rw [← (Prod.mk.inj hkey₂).1]; exact (Nat.mul_div_cancel' huva₂).symm
    have hb_fix_eq : e₂.1.2 = b_fix := by
      unfold b_fix; rw [← (Prod.mk.inj hkey₂).2]; exact (Nat.mul_div_cancel' hrsb₂).symm
    have hcop_fix : Nat.Coprime a_fix b_fix := ha_fix_eq ▸ hb_fix_eq ▸ hcop₂
    have ha_pos : 1 ≤ a_fix := ha_fix_eq ▸ (mem_Icc.mp ep₂.haJ).1
    have hb_pos : 1 ≤ b_fix := hb_fix_eq ▸ (mem_Icc.mp ep₂.hbJ).1
    have h2i_le_a : 2 ^ i ≤ a_fix := by
      rw [← ha_fix_eq, ← hli₂]
      exact Nat.pow_log_le_self 2 (by have := (mem_Icc.mp ep₂.haJ).1; omega)
    have h2j_le_b : 2 ^ j ≤ b_fix := by
      rw [← hb_fix_eq, ← hlj₂]
      exact Nat.pow_log_le_self 2 (by have := (mem_Icc.mp ep₂.hbJ).1; omega)
    have hab_le_n : a_fix * b_fix ≤ n := by
      have ha_lt_b : a_fix < b_fix := by
        have : (a_fix : ℝ) < b_fix := ha_fix_eq ▸ hb_fix_eq ▸ ep₂.hab_lt
        exact_mod_cast this
      have hb3 : b_fix ^ 3 ≤ n := hb_fix_eq ▸ ep₂.hb3
      have h1 : a_fix * b_fix ≤ b_fix * b_fix := Nat.mul_le_mul_right b_fix ha_lt_b.le
      have h2 : b_fix * b_fix ≤ b_fix * b_fix * b_fix := Nat.le_mul_of_pos_right _ hb_pos
      exact (h1.trans h2).trans (by simpa [pow_succ, pow_zero, one_mul] using hb3)
    have hB1_sub : (Finset.Icc 1 D).filter (fun p => p.Prime ∧ (p = 2 ∨ p ∣ a_fix * b_fix)) ⊆
        {2, u, v, r, s} := by
      intro p hp
      obtain ⟨hpI, hpp, h2 | hdiv⟩ := mem_filter.mp hp
      · simp [h2]
      · have hp32 : p ^ 32 ≤ n := (Nat.pow_le_pow_left (mem_Icc.mp hpI).2 32).trans hD32
        rcases hpp.dvd_mul.mp hdiv with hda | hdb
        · rcases hpp.dvd_mul.mp hda with hduv | hda'
          · rcases hpp.dvd_mul.mp hduv with hdu | hdv
            · simp [(Nat.prime_dvd_prime_iff_eq hpp hu).mp hdu]
            · simp [(Nat.prime_dvd_prime_iff_eq hpp hv).mp hdv]
          · have : n < p ^ 32 := hra'₂ p hpp (by
              have : e₂.1.1 / (u * v) = a' := (Prod.mk.inj hkey₂).1
              rwa [this])
            omega
        · rcases hpp.dvd_mul.mp hdb with hdrs | hdb'
          · rcases hpp.dvd_mul.mp hdrs with hdr | hds
            · simp [(Nat.prime_dvd_prime_iff_eq hpp hr).mp hdr]
            · simp [(Nat.prime_dvd_prime_iff_eq hpp hs).mp hds]
          · have : n < p ^ 32 := hrb'₂ p hpp (by
              have : e₂.1.2 / (r * s) = b' := (Prod.mk.inj hkey₂).2
              rwa [this])
            omega
    have hcard_inj : (F_ij.filter (fun e => abKey e = (a', b'))).card ≤
        ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq =>
          a_fix * pq.1 + b_fix * pq.2 = n ∧ pq.1.Prime ∧ pq.2.Prime ∧
          n < pq.1 ^ 2 ∧ n < pq.2 ^ 2)).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.2) ?_ ?_
      · intro e he
        obtain ⟨he_ij, hke⟩ := mem_filter.mp (Finset.mem_coe.mp he)
        have ep := (hF e he_ij).1
        obtain ⟨_, _, _, _, huva, hrsb, _, _, _, _, _, _, _, _⟩ :=
          elem_structural ep.hoda ep.hodb hu hv hr hs huv hrs ep.hsig_a ep.hsig_b ep.hcn
            (mem_Icc.mp ep.haJ).2 (mem_Icc.mp ep.hbJ).2
        have ha_eq : e.1.1 = a_fix := by
          unfold a_fix; rw [← (Prod.mk.inj hke).1]; exact (Nat.mul_div_cancel' huva).symm
        have hb_eq : e.1.2 = b_fix := by
          unfold b_fix; rw [← (Prod.mk.inj hke).2]; exact (Nat.mul_div_cancel' hrsb).symm
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ep.hpJ, ep.hqJ⟩,
          by rw [← ha_eq, ← hb_eq]; exact ep.heq, ep.hp, ep.hq, ep.hpn, ep.hqn⟩)
      · intro x hx y hy hxy
        obtain ⟨hx_ij, hkx⟩ := mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hy_ij, hky⟩ := mem_filter.mp (Finset.mem_coe.mp hy)
        have epx := (hF x hx_ij).1
        have epy := (hF y hy_ij).1
        obtain ⟨_, _, _, _, huvax, hrsbx, _, _, _, _, _, _, _, _⟩ :=
          elem_structural epx.hoda epx.hodb hu hv hr hs huv hrs epx.hsig_a epx.hsig_b epx.hcn
            (mem_Icc.mp epx.haJ).2 (mem_Icc.mp epx.hbJ).2
        obtain ⟨_, _, _, _, huvay, hrsby, _, _, _, _, _, _, _, _⟩ :=
          elem_structural epy.hoda epy.hodb hu hv hr hs huv hrs epy.hsig_a epy.hsig_b epy.hcn
            (mem_Icc.mp epy.haJ).2 (mem_Icc.mp epy.hbJ).2
        have hxa : x.1.1 = a_fix := by unfold a_fix; rw [← (Prod.mk.inj hkx).1]; exact (Nat.mul_div_cancel' huvax).symm
        have hxb : x.1.2 = b_fix := by unfold b_fix; rw [← (Prod.mk.inj hkx).2]; exact (Nat.mul_div_cancel' hrsbx).symm
        have hya : y.1.1 = a_fix := by unfold a_fix; rw [← (Prod.mk.inj hky).1]; exact (Nat.mul_div_cancel' huvay).symm
        have hyb : y.1.2 = b_fix := by unfold b_fix; rw [← (Prod.mk.inj hky).2]; exact (Nat.mul_div_cancel' hrsby).symm
        exact Prod.ext (Prod.ext (hxa.trans hya.symm) (hxb.trans hyb.symm)) hxy
    have h2d := prime_pair_coprime_bound n a_fix b_fix D σ hD1 hD2n hcop_fix
      ha_pos hb_pos hab_le_n
      (by convert B1_prod_bound D u v r s a_fix b_fix hu3 hv3 hr3 hs3 hB1_sub)
      (by convert hσ_eq ▸ B2_prod_le_sigma n D T (a_fix * b_fix) hDT) hσ_pos
    have hX0_le : (((n / (a_fix * b_fix) : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j) := by
      have h1 : ((n / (a_fix * b_fix) : ℕ) : ℝ) ≤ (n : ℝ) / ((a_fix : ℝ) * b_fix) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n (a_fix * b_fix)
      have h2 : (1 : ℝ) ≤ (n : ℝ) / ((a_fix : ℝ) * b_fix) := by
        rw [one_le_div (by positivity)]; exact_mod_cast hab_le_n
      have h3 : (n : ℝ) / ((a_fix : ℝ) * b_fix) ≤ (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (mul_le_mul (by exact_mod_cast h2i_le_a) (by exact_mod_cast h2j_le_b) (by positivity) (by positivity))
      linarith [show 2 * ((n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j)) =
        2 * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j) by ring]
    have hD4_le : (D : ℝ) ^ 4 ≤ σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) := by
      have h2i_le_n13 : (2 : ℝ) ^ i * (2 : ℝ) ^ j ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        have hab3 : ((a_fix * b_fix : ℕ) : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) := by
          have ha_lt_b : a_fix < b_fix := by
            have : (a_fix : ℝ) < b_fix := ha_fix_eq ▸ hb_fix_eq ▸ ep₂.hab_lt
            exact_mod_cast this
          have hb3 : b_fix ^ 3 ≤ n := hb_fix_eq ▸ ep₂.hb3
          have hab_sq : a_fix * b_fix ≤ b_fix ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_right b_fix ha_lt_b.le
          have hpow3 : (a_fix * b_fix) ^ 3 ≤ (b_fix ^ 3) ^ 2 := by
            calc (a_fix * b_fix) ^ 3 ≤ (b_fix ^ 2) ^ 3 := Nat.pow_le_pow_left hab_sq 3
              _ = (b_fix ^ 3) ^ 2 := by ring
          exact_mod_cast hpow3.trans (Nat.pow_le_pow_left hb3 2)
        have h1 := Real.rpow_le_rpow (by positivity) hab3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast ((a_fix * b_fix : ℕ) : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
          show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
          show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h1
        have h2 : (2 : ℝ) ^ i * (2 : ℝ) ^ j ≤ ((a_fix * b_fix : ℕ) : ℝ) := by
          push_cast
          exact mul_le_mul (by exact_mod_cast h2i_le_a) (by exact_mod_cast h2j_le_b) (by positivity) (by positivity)
        exact h2.trans h1
      rw [le_div_iff₀ (by positivity)]
      calc (D : ℝ) ^ 4 * ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2)
          = ((D : ℝ) ^ 4 * L ^ 2) * ((2 : ℝ) ^ i * (2 : ℝ) ^ j) := by ring
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
            mul_le_mul hD4L2 h2i_le_n13 (by positivity) (by positivity)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ σ * (n : ℝ) := by nlinarith
    have hsqlog : (L / 128) ^ 2 ≤ (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogSqrtD 2
    have hterm1 : 103 * σ * (((n / (a_fix * b_fix) : ℕ) : ℝ) + 1) /
        (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 ≤
        3375104 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) := by
      have h1 : 103 * σ * (((n / (a_fix * b_fix) : ℕ) : ℝ) + 1) /
          (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 ≤
          103 * σ * (2 * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j)) / (L / 128) ^ 2 := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hsqlog
        exact mul_le_mul_of_nonneg_left hX0_le (by positivity)
      refine h1.trans_eq ?_
      have h2ij : (2 : ℝ) ^ i * (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2ij, hLpos.ne']
      ring
    calc ((F_ij.filter (fun e => abKey e = (a', b'))).card : ℝ)
        ≤ (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun pq =>
            a_fix * pq.1 + b_fix * pq.2 = n ∧ pq.1.Prime ∧ pq.2.Prime ∧
            n < pq.1 ^ 2 ∧ n < pq.2 ^ 2)).card : ℝ) := by exact_mod_cast hcard_inj
      _ ≤ 103 * σ * (((n / (a_fix * b_fix) : ℕ) : ℝ) + 1) /
            (Real.log ((Nat.sqrt D : ℝ) + 1)) ^ 2 + (D : ℝ) ^ 4 := h2d
      _ ≤ 3375104 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) +
            σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) := by linarith
      _ ≤ 4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) := by
          have hnn : 0 ≤ σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) := by positivity
          linarith [show 3375104 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) =
            3375104 * (σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2)) by ring,
            show 4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2) =
            4000000 * (σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2)) by ring]
  have hFij_sum : (F_ij.card : ℝ) ≤
      ((A'.card : ℝ) * (B'.card : ℝ)) * (4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2)) := by
    have hfib : (F_ij.card : ℝ) = ∑ z ∈ A' ×ˢ B', ((F_ij.filter (fun e => abKey e = z)).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps_ij]
      exact Finset.sum_congr rfl fun z _ => (Finset.card_eq_sum_ones _).symm
    rw [hfib]
    calc ∑ z ∈ A' ×ˢ B', ((F_ij.filter (fun e => abKey e = z)).card : ℝ)
        ≤ ∑ _z ∈ A' ×ˢ B', (4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2)) :=
          Finset.sum_le_sum hfib_ij
      _ = ((A'.card : ℝ) * (B'.card : ℝ)) *
          (4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2)) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have hAB_prod : (A'.card : ℝ) * (B'.card : ℝ) ≤
      (193 * (2 : ℝ) ^ i / ((u : ℝ) * v * L)) * (193 * (2 : ℝ) ^ j / ((r : ℝ) * s * L)) :=
    mul_le_mul hA'_bound hB'_bound (Nat.cast_nonneg _) (by positivity)
  have hFij_final : (F_ij.card : ℝ) ≤
      (193 * 193 * 4000000 : ℝ) * σ * (n : ℝ) / ((u : ℝ) * v * r * s * L ^ 4) := by
    refine hFij_sum.trans ?_
    have h1 := mul_le_mul_of_nonneg_right hAB_prod
      (by positivity : (0 : ℝ) ≤ 4000000 * σ * (n : ℝ) / ((2 : ℝ) ^ i * (2 : ℝ) ^ j * L ^ 2))
    refine h1.trans_eq ?_
    have h2i0 : (2 : ℝ) ^ i ≠ 0 := by positivity
    have h2j0 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have huvrs0 : (u : ℝ) * v * r * s ≠ 0 := by positivity
    field_simp [h2i0, h2j0, huvrs0, hLpos.ne']
  have hmul := mul_le_mul_of_nonneg_right hFij_final (by positivity : (0 : ℝ) ≤ (u : ℝ) * v * r * s * L ^ 4)
  have hcancel : (193 * 193 * 4000000 : ℝ) * σ * (n : ℝ) / ((u : ℝ) * v * r * s * L ^ 4) *
      ((u : ℝ) * v * r * s * L ^ 4) = (193 * 193 * 4000000 : ℝ) * σ * (n : ℝ) := by
    have huvrsL : (u : ℝ) * v * r * s * L ^ 4 ≠ 0 := by positivity
    field_simp [huvrsL]
  rw [hcancel] at hmul
  have hconst_le : (193 * 193 * 4000000 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
  have hsn_nn : 0 ≤ σ * (n : ℝ) := by positivity
  calc (F_ij.card : ℝ) * u * v * r * s * L ^ 4
      = (F_ij.card : ℝ) * ((u : ℝ) * v * r * s * L ^ 4) := by ring
    _ ≤ (193 * 193 * 4000000 : ℝ) * σ * (n : ℝ) := hmul
    _ ≤ (10 : ℝ) ^ 12 * σ * (n : ℝ) := by nlinarith

lemma ep03_cop_bound (n u v r s T : ℕ) (L σ : ℝ)
    (F_cop : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hn4 : 4 ≤ n) (hu : u.Prime) (hv : v.Prime) (hr : r.Prime) (hs : s.Prime)
    (huv : u < v) (hrs : r < s)
    (hu3 : 3 ≤ u) (hv3 : 3 ≤ v) (hr3 : 3 ≤ r) (hs3 : 3 ≤ s)
    (huv8 : (u * v) ^ 8 ≤ n) (hrs8 : (r * s) ^ 8 ≤ n)
    (hT_def : T = ((Finset.Icc 1 n).filter (fun j => j ^ 16 ≤ n)).card)
    (hLpos : 0 < L)
    (hlogD : L / 64 ≤ Real.log ((((Finset.Icc 1 n).filter (fun j => j ^ 32 ≤ n)).card : ℝ) + 1))
    (hlogSqrtD : L / 128 ≤ Real.log ((Nat.sqrt (((Finset.Icc 1 n).filter (fun j => j ^ 32 ≤ n)).card) : ℝ) + 1))
    (hD2L : ((((Finset.Icc 1 n).filter (fun j => j ^ 32 ≤ n)).card : ℝ) ^ 2) * L ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hD4L2 : ((((Finset.Icc 1 n).filter (fun j => j ^ 32 ≤ n)).card : ℝ) ^ 4) * L ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hn18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hlog2 : (Nat.log 2 n : ℝ) + 1 ≤ 3 * L)
    (hσ_ge1 : (1 : ℝ) ≤ σ)
    (hσ_eq : σ = ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n), ((l : ℝ) - 1) / ((l : ℝ) - 2))
    (hF : ∀ e ∈ F_cop, Ep03Valid n u v r s e ∧ Nat.Coprime e.1.1 e.1.2) :
    (F_cop.card : ℝ) * u * v * r * s * L ^ 2 ≤ 9 * (10 : ℝ) ^ 12 * σ * n := by
  let D := ((Finset.Icc 1 n).filter (fun j => j ^ 32 ≤ n)).card
  obtain ⟨hD1, hD32, _⟩ := sig_card_root_bounds n (by omega) 32 (by decide)
  change 1 ≤ D at hD1
  change D ^ 32 ≤ n at hD32
  obtain ⟨hT1, hT16, hTnext⟩ := sig_card_root_bounds n (by omega) 16 (by decide)
  rw [← hT_def] at hT1 hT16 hTnext
  have hDT : D ≤ T := by
    by_contra h
    have h1 : T + 1 ≤ D := by omega
    have h2 : (T + 1) ^ 16 ≤ D ^ 32 :=
      (Nat.pow_le_pow_left h1 16).trans (Nat.pow_le_pow_right hD1 (by decide : 16 ≤ 32))
    omega
  let K := Nat.log 2 n
  let Boxes := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  let boxOf : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun e => (Nat.log 2 e.1.1, Nat.log 2 e.1.2)
  have hmaps_cop : ∀ e ∈ F_cop, boxOf e ∈ Boxes := by
    intro e he
    have ep := (hF e he).1
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Icc.mp ep.haJ).2)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Icc.mp ep.hbJ).2))⟩
  have hbox_le : ∀ z ∈ Boxes,
      ((F_cop.filter (fun e => boxOf e = z)).card : ℝ) * u * v * r * s * L ^ 4 ≤
        (10 : ℝ) ^ 12 * σ * n := by
    rintro ⟨i, j⟩ _
    refine ep03_cop_box_bound n u v r s D T i j L σ (F_cop.filter (fun e => boxOf e = (i, j)))
      hn4 hu hv hr hs huv hrs hu3 hv3 hr3 hs3 huv8 hrs8 hD1 hD32 hDT
      hLpos hlogD hlogSqrtD hD2L hD4L2 hn18 hσ_ge1 hσ_eq ?_
    intro e he
    obtain ⟨he_cop, hbox⟩ := mem_filter.mp he
    obtain ⟨ep, hcop⟩ := hF e he_cop
    exact ⟨ep, hcop, (Prod.mk.inj hbox).1, (Prod.mk.inj hbox).2⟩
  have hfib : (F_cop.card : ℝ) = ∑ z ∈ Boxes, ((F_cop.filter (fun e => boxOf e = z)).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps_cop]
    exact Finset.sum_congr rfl fun z _ => (Finset.card_eq_sum_ones _).symm
  have hL4 : (F_cop.card : ℝ) * u * v * r * s * L ^ 4 ≤
      (Boxes.card : ℝ) * ((10 : ℝ) ^ 12 * σ * n) := by
    rw [hfib]
    have hdist : (∑ z ∈ Boxes, ((F_cop.filter (fun e => boxOf e = z)).card : ℝ)) * u * v * r * s * L ^ 4 =
        ∑ z ∈ Boxes, ((F_cop.filter (fun e => boxOf e = z)).card : ℝ) * u * v * r * s * L ^ 4 := by
      simp_rw [Finset.sum_mul]
    rw [hdist]
    calc ∑ z ∈ Boxes, ((F_cop.filter (fun e => boxOf e = z)).card : ℝ) * u * v * r * s * L ^ 4
        ≤ ∑ _z ∈ Boxes, ((10 : ℝ) ^ 12 * σ * n) := Finset.sum_le_sum hbox_le
      _ = (Boxes.card : ℝ) * ((10 : ℝ) ^ 12 * σ * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBoxes_card : (Boxes.card : ℝ) ≤ 9 * L ^ 2 := by
    have hc : (Boxes.card : ℝ) = ((K : ℝ) + 1) ^ 2 := by
      unfold Boxes
      rw [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sq]
    rw [hc]
    have hsq := pow_le_pow_left₀ (by positivity) hlog2 2
    linarith [show (3 * L) ^ 2 = 9 * L ^ 2 by ring]
  have hmul_L2 : (F_cop.card : ℝ) * u * v * r * s * L ^ 2 * L ^ 2 ≤
      (9 * (10 : ℝ) ^ 12 * σ * n) * L ^ 2 := by
    calc (F_cop.card : ℝ) * u * v * r * s * L ^ 2 * L ^ 2
        = (F_cop.card : ℝ) * u * v * r * s * L ^ 4 := by ring
      _ ≤ (Boxes.card : ℝ) * ((10 : ℝ) ^ 12 * σ * n) := hL4
      _ ≤ (9 * L ^ 2) * ((10 : ℝ) ^ 12 * σ * n) :=
          mul_le_mul_of_nonneg_right hBoxes_card (by positivity)
      _ = (9 * (10 : ℝ) ^ 12 * σ * n) * L ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul_L2 (sq_pos_of_pos hLpos)

end
end Ep03Aux

theorem Conjectures.TriangleLogSaving.Ep03 : (open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
let σ : ℝ := ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
 ((l:ℝ)-1)/((l:ℝ)-2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let P := pick E fun e => Odd e.1.1 ∧ Odd e.1.2 ∧ pos e.1.1 ∧ pos e.1.2 ∧
 Nat.Coprime n ((sig e.1.1).lcm id * (sig e.1.2).lcm id)
∀ u v r s : ℕ, u.Prime → v.Prime → r.Prime → s.Prime → u < v → r < s →
 let F := P.filter fun e => sig e.1.1 = {1,u,v} ∧ sig e.1.2 = {1,r,s}
 (F.card:ℝ) * u * v * r * s * L^2 ≤ C * σ * n) := by
  classical
  open Finset Ep03Aux in
  obtain ⟨N, hN4, hN⟩ := Ep03Aux.eventually_ep03_params
  refine ⟨(10 : ℝ) ^ 14, by positivity, N, hN4, fun n hn _ => ?_⟩
  intro L m J E c sig T σ pos pick P u v r s hu hv hr hs huv hrs F
  obtain ⟨hLpos, hlogD, hlogSqrtD, hnoncop_asym, hD2L, hD4L2, hn18, hlog2⟩ := hN n hn
  have hσ_ge1 : (1 : ℝ) ≤ σ := by
    refine Ep03Aux.real_one_le_prod _ _ fun l hl => ?_
    have hl3 : (3 : ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hl).1).1
    rw [one_le_div (by linarith)]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hemp : F = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    simp only [zero_mul]
    positivity
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hF_valid : ∀ e ∈ F, Ep03Aux.Ep03Valid n u v r s e := by
    intro e he
    obtain ⟨heP, hsa, hsb⟩ := mem_filter.mp he
    have heP' : e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧ pos e.1.1 ∧ pos e.1.2 ∧
        Nat.Coprime n ((sig e.1.1).lcm id * (sig e.1.2).lcm id) := by
      dsimp only [P, pick] at heP
      rw [@Finset.mem_filter] at heP
      exact heP
    obtain ⟨heE, hoda, hodb, _, _, hcn⟩ := heP'
    obtain ⟨heJ, heq, _, hp, hq, hpn, hqn, _, _, ha4, hb3, hab_exp⟩ := mem_filter.mp heE
    obtain ⟨h1, h2⟩ := mem_product.mp heJ
    obtain ⟨haJ, hbJ⟩ := mem_product.mp h1
    obtain ⟨hpJ, hqJ⟩ := mem_product.mp h2
    have hab_lt : (e.1.1 : ℝ) < e.1.2 := by
      have hexp : (1 : ℝ) ≤ Real.exp (L ^ (3 / 50 : ℝ)) :=
        Real.one_le_exp (Real.rpow_nonneg hLpos.le _)
      have ha_pos : (0 : ℝ) ≤ e.1.1 := Nat.cast_nonneg _
      nlinarith
    exact ⟨haJ, hbJ, hpJ, hqJ, heq, hp, hq, hpn, hqn, ha4, hb3, hab_lt, hoda, hodb, hsa, hsb, hcn⟩
  have ep₀ := hF_valid e₀ he₀
  obtain ⟨hu3, hv3, hr3, hs3, _, _, huv8, hrs8, _, _, hcn_u, hcn_v, hcn_r, hcn_s⟩ :=
    Ep03Aux.elem_structural ep₀.hoda ep₀.hodb hu hv hr hs huv hrs ep₀.hsig_a ep₀.hsig_b ep₀.hcn
      (mem_Icc.mp ep₀.haJ).2 (mem_Icc.mp ep₀.hbJ).2
  let F_cop := F.filter (fun e => Nat.Coprime e.1.1 e.1.2)
  let F_noncop := F.filter (fun e => ¬ Nat.Coprime e.1.1 e.1.2)
  have hF_split : (F.card : ℝ) = (F_cop.card : ℝ) + (F_noncop.card : ℝ) := by
    exact_mod_cast (Ep03Aux.card_filter_add_not F (fun e => Nat.Coprime e.1.1 e.1.2)).symm
  have hF_noncop_le : (F_noncop.card : ℝ) * u * v * r * s * L ^ 2 ≤ σ * n :=
    Ep03Aux.ep03_noncop_bound n u v r s L σ F_noncop (by omega) hu hv hr hs huv hrs
      rfl hLpos hσ_ge1 hnoncop_asym hcn_u hcn_v hcn_r hcn_s
      (fun e he => ⟨hF_valid e (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  have hF_cop_le : (F_cop.card : ℝ) * u * v * r * s * L ^ 2 ≤ 9 * (10 : ℝ) ^ 12 * σ * n :=
    Ep03Aux.ep03_cop_bound n u v r s T L σ F_cop (by omega) hu hv hr hs huv hrs
      hu3 hv3 hr3 hs3 huv8 hrs8 rfl hLpos hlogD hlogSqrtD hD2L hD4L2 hn18 hlog2 hσ_ge1 rfl
      (fun e he => ⟨hF_valid e (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  have htot : (F.card : ℝ) * u * v * r * s * L ^ 2 =
      (F_cop.card : ℝ) * u * v * r * s * L ^ 2 + (F_noncop.card : ℝ) * u * v * r * s * L ^ 2 := by
    rw [hF_split]; ring
  rw [htot]
  have hsn_nn : 0 ≤ σ * (n : ℝ) := by positivity
  linarith [hF_cop_le, hF_noncop_le, show (9 * (10 : ℝ) ^ 12 + 1) * (σ * n) ≤ (10 : ℝ) ^ 14 * σ * n by nlinarith]
