import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
noncomputable section

open Finset Equiv TothP1 TothP1B
open scoped Classical BigOperators Polynomial

namespace TothP1C

/-! ### Part 1: Transposition Markov kernel `Kperm` on `G n` -/

def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

lemma card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n * (n - 1) := by
  have hdisj : Disjoint (offDiagPairs n) (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : offDiagPairs n ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
    ext p; simp only [Finset.mem_union, offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨i, h1, h2⟩ => h1.symm.trans h2⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
  cases n with
  | zero => simp at htot; omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

def Kperm (n : ℕ) (f : G n → ℝ) (σ : G n) : ℝ :=
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p ∈ offDiagPairs n, f (σ * Equiv.swap p.1 p.2)

lemma Kperm_add (n : ℕ) (f g : G n → ℝ) :
    Kperm n (f + g) = Kperm n f + Kperm n g := by
  funext σ; unfold Kperm; simp [Finset.sum_add_distrib, mul_add]

lemma Kperm_smul (n : ℕ) (c : ℝ) (f : G n → ℝ) :
    Kperm n (c • f) = c • Kperm n f := by
  funext σ; unfold Kperm; simp [← Finset.mul_sum]; ring

lemma Kperm_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → G n → ℝ) :
    Kperm n (∑ i ∈ s, f i) = ∑ i ∈ s, Kperm n (f i) := by
  induction s using Finset.induction_on with
  | empty => funext σ; simp [Kperm]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Kperm_add, ih, Finset.sum_insert hx]

lemma Kperm_selfAdjoint (n : ℕ) (f g : G n → ℝ) :
    ipPerm n f (Kperm n g) = ipPerm n (Kperm n f) g := by
  unfold ipPerm Kperm
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  let e : Equiv.Perm (G n) := Equiv.mulRight (Equiv.swap p.1 p.2)
  have he := Equiv.sum_comp e (fun σ : G n =>
    (1 / (n.factorial : ℝ)) * (f σ * ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * g (σ * Equiv.swap p.1 p.2))))
  rw [← he]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsq : σ * Equiv.swap p.1 p.2 * Equiv.swap p.1 p.2 = σ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  dsimp [e]
  rw [hsq]
  ring

lemma Kperm_conj (n : ℕ) (f : G n → ℝ) (hf : ∀ σ τ : G n, f (τ * σ * τ⁻¹) = f σ)
    (σ τ : G n) : Kperm n f (τ * σ * τ⁻¹) = Kperm n f σ := by
  unfold Kperm
  congr 1
  refine Finset.sum_bij (fun p _ => (τ⁻¹ p.1, τ⁻¹ p.2))
    (fun p hp => by
      rw [offDiagPairs, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, fun h => hp.2 (τ⁻¹.injective h)⟩)
    (fun p₁ _ p₂ _ h => by
      have h1 := τ⁻¹.injective (Prod.mk.inj h).1
      have h2 := τ⁻¹.injective (Prod.mk.inj h).2
      exact Prod.ext h1 h2)
    (fun q hq => by
      refine ⟨(τ q.1, τ q.2), ?_, by simp⟩
      rw [offDiagPairs, Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, fun h => hq.2 (τ.injective h)⟩)
    (fun p _ => ?_)
  have hswap : Equiv.swap p.1 p.2 = τ * Equiv.swap (τ⁻¹ p.1) (τ⁻¹ p.2) * τ⁻¹ := by
    refine Equiv.ext fun x => ?_
    simp only [Equiv.Perm.mul_apply]
    by_cases h1x : x = p.1
    · subst h1x; simp [Equiv.swap_apply_left]
    · by_cases h2x : x = p.2
      · subst h2x; simp [Equiv.swap_apply_right]
      · have h1' : τ⁻¹ x ≠ τ⁻¹ p.1 := fun h => h1x (τ⁻¹.injective h)
        have h2' : τ⁻¹ x ≠ τ⁻¹ p.2 := fun h => h2x (τ⁻¹.injective h)
        change Equiv.swap p.1 p.2 x = τ (Equiv.swap (τ⁻¹ p.1) (τ⁻¹ p.2) (τ⁻¹ x))
        rw [Equiv.swap_apply_of_ne_of_ne h1x h2x, Equiv.swap_apply_of_ne_of_ne h1' h2']
        exact (Equiv.apply_symm_apply τ x).symm
  have hconj : τ * σ * τ⁻¹ * Equiv.swap p.1 p.2 = τ * (σ * Equiv.swap (τ⁻¹ p.1) (τ⁻¹ p.2)) * τ⁻¹ := by
    rw [hswap]; group
  rw [hconj, hf]

lemma Kperm_abs_le_max {n : ℕ} (hn : 2 ≤ n) (f : G n → ℝ) (M : ℝ) (hM : ∀ σ, |f σ| ≤ M)
    (σ : G n) : |Kperm n f σ| ≤ M := by
  unfold Kperm
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hden)]
  calc (1 / ((n : ℝ) * ((n : ℝ) - 1))) * |∑ p ∈ offDiagPairs n, f (σ * Equiv.swap p.1 p.2)|
      ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p ∈ offDiagPairs n, |f (σ * Equiv.swap p.1 p.2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_pos.mpr hden).le
    _ ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ _p ∈ offDiagPairs n, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hM _) (one_div_pos.mpr hden).le
    _ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ((offDiagPairs n).card * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = M := by
        have hn1 : (n : ℝ) - 1 ≠ 0 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hn0 : (n : ℝ) ≠ 0 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [card_offDiagPairs, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        field_simp [hn0, hn1]

/-! ### Part 2: Orbit merge and split under right multiplication by `Equiv.swap a b` -/

private lemma pow_swap_outside {n : ℕ} (σ : G n) {a b x : Fin n}
    (ha : x ∉ orbitOf σ a) (hb : x ∉ orbitOf σ b) :
    ∀ t : ℕ, ((σ * Equiv.swap a b) ^ t) x = (σ ^ t) x := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    have hna : (σ ^ t) x ≠ a := by
      intro h; apply ha; rw [mem_orbitOf]
      exact Equiv.Perm.SameCycle.symm ⟨(t : ℤ), by change (σ ^ (t : ℤ)) x = a; rw [zpow_natCast]; exact h⟩
    have hnb : (σ ^ t) x ≠ b := by
      intro h; apply hb; rw [mem_orbitOf]
      exact Equiv.Perm.SameCycle.symm ⟨(t : ℤ), by change (σ ^ (t : ℤ)) x = b; rw [zpow_natCast]; exact h⟩
    change σ (Equiv.swap a b ((σ ^ t) x)) = σ ((σ ^ t) x)
    rw [Equiv.swap_apply_of_ne_of_ne hna hnb]

private lemma orbitOf_swap_outside {n : ℕ} (σ : G n) {a b x : Fin n}
    (ha : x ∉ orbitOf σ a) (hb : x ∉ orbitOf σ b) :
    orbitOf (σ * Equiv.swap a b) x = orbitOf σ x := by
  ext y
  simp only [mem_orbitOf]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := sameCycle_exists_nat h
    rw [pow_swap_outside σ ha hb t] at ht
    exact ⟨(t : ℤ), by change (σ ^ (t : ℤ)) x = y; rw [zpow_natCast]; exact ht⟩
  · intro h
    obtain ⟨t, ht⟩ := sameCycle_exists_nat h
    refine ⟨(t : ℤ), ?_⟩
    change ((σ * Equiv.swap a b) ^ (t : ℤ)) x = y
    rw [zpow_natCast, pow_swap_outside σ ha hb t, ht]

lemma orbits_mul_swap_disjoint {n : ℕ} (σ : G n) {a b : Fin n}
    (hns : ¬ σ.SameCycle a b) :
    orbits (σ * Equiv.swap a b) =
      insert (orbitOf σ a ∪ orbitOf σ b) (((orbits σ).erase (orbitOf σ a)).erase (orbitOf σ b)) := by
  set σ' := σ * Equiv.swap a b
  have hdisj : Disjoint (orbitOf σ a) (orbitOf σ b) :=
    orbitOf_disjoint_of_ne (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      (fun h => hns (orbitOf_eq_iff.mp h))
  have hb_notin : b ∉ orbitOf σ a := fun h => hns (mem_orbitOf.mp h)
  have ha_notin : a ∉ orbitOf σ b := fun h => hns (mem_orbitOf.mp h).symm
  have hpa := orbit_pow_bijection σ a
  have hpb := orbit_pow_bijection σ b
  set p := (orbitOf σ a).card
  set q := (orbitOf σ b).card
  have hp_pos : 0 < p := orbitOf_card_pos σ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hq_pos : 0 < q := orbitOf_card_pos σ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  -- Track σ' powers starting at a: for 1 ≤ t ≤ q, (σ'^t) a = (σ^t) b
  have hstep_b : ∀ t : ℕ, 1 ≤ t → t ≤ q → (σ' ^ t) a = (σ ^ t) b := by
    intro t h1 hle
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        simp [σ', Equiv.swap_apply_left]
      | succ t =>
        have ht1 : 1 ≤ t + 1 := by omega
        have htle : t + 1 ≤ q := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih ht1 htle]
        have hne_b : (σ ^ (t + 1)) b ≠ b := by
          intro h
          have := hpb.1 (t + 1) 0 (by omega) hq_pos (by simpa using h)
          omega
        have hne_a : (σ ^ (t + 1)) b ≠ a := by
          intro h
          apply ha_notin
          rw [← h, mem_orbitOf]
          exact ⟨((t + 1 : ℕ) : ℤ), by change (σ ^ ((t + 1 : ℕ) : ℤ)) b = _; rw [zpow_natCast]⟩
        dsimp only [σ']
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Equiv.Perm.mul_apply,
          ← pow_succ']
  have hstep_a : ∀ t : ℕ, 1 ≤ t → t ≤ p → (σ' ^ (q + t)) a = (σ ^ t) a := by
    intro t h1 hle
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        rw [show q + (0 + 1) = q + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
          hstep_b q hq_pos le_rfl, hpb.2.1]
        simp [σ', Equiv.swap_apply_right]
      | succ t =>
        have ht1 : 1 ≤ t + 1 := by omega
        have htle : t + 1 ≤ p := by omega
        have hrew : q + (t + 1 + 1) = (q + (t + 1)) + 1 := by omega
        rw [hrew, pow_succ', Equiv.Perm.mul_apply, ih ht1 htle]
        have hne_a : (σ ^ (t + 1)) a ≠ a := by
          intro h
          have := hpa.1 (t + 1) 0 (by omega) hp_pos (by simpa using h)
          omega
        have hne_b : (σ ^ (t + 1)) a ≠ b := by
          intro h
          apply hb_notin
          rw [← h, mem_orbitOf]
          exact ⟨((t + 1 : ℕ) : ℤ), by change (σ ^ ((t + 1 : ℕ) : ℤ)) a = _; rw [zpow_natCast]⟩
        dsimp only [σ']
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Equiv.Perm.mul_apply,
          ← pow_succ']
  have horb_a : orbitOf σ' a = orbitOf σ a ∪ orbitOf σ b := by
    ext y
    constructor
    · intro hy
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have h1 : a ∈ orbitOf σ' y := mem_orbitOf.mpr (mem_orbitOf.mp hy).symm
      rw [orbitOf_swap_outside σ hnot.1 hnot.2] at h1
      exact hnot.1 (mem_orbitOf.mpr (mem_orbitOf.mp h1).symm)
    · intro hy
      rcases Finset.mem_union.mp hy with hya | hyb
      · rw [hpa.2.2] at hya
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hya
        have htlt : t < p := Finset.mem_range.mp ht
        by_cases ht0 : t = 0
        · subst ht0; simpa using self_mem_orbitOf σ' a
        · rw [← hstep_a t (by omega) htlt.le]
          exact mem_orbitOf.mpr ⟨((q + t : ℕ) : ℤ), by change (σ' ^ ((q + t : ℕ) : ℤ)) a = _; rw [zpow_natCast]⟩
      · rw [hpb.2.2] at hyb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hyb
        have htlt : t < q := Finset.mem_range.mp ht
        by_cases ht0 : t = 0
        · subst ht0
          have hq_eq : (σ' ^ q) a = b := by rw [hstep_b q hq_pos le_rfl, hpb.2.1]
          simpa [← hq_eq] using (mem_orbitOf.mpr ⟨(q : ℤ), by change (σ' ^ (q : ℤ)) a = _; rw [zpow_natCast]⟩ : (σ' ^ q) a ∈ orbitOf σ' a)
        · rw [← hstep_b t (by omega) htlt.le]
          exact mem_orbitOf.mpr ⟨(t : ℤ), by change (σ' ^ (t : ℤ)) a = _; rw [zpow_natCast]⟩
  ext S
  simp only [Finset.mem_insert, Finset.mem_erase, orbits, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ orbitOf σ a ∪ orbitOf σ b
    · left
      rw [← horb_a] at hx ⊢
      exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx).symm
    · right
      rw [Finset.mem_union, not_or] at hx
      rw [orbitOf_swap_outside σ hx.1 hx.2]
      refine ⟨?_, ?_, x, rfl⟩
      · intro h; exact hx.2 (h ▸ self_mem_orbitOf σ x)
      · intro h; exact hx.1 (h ▸ self_mem_orbitOf σ x)
  · rintro (rfl | ⟨hnb, hna, x, rfl⟩)
    · exact ⟨a, horb_a⟩
    · have hx_a : x ∉ orbitOf σ a := fun h => hna (orbitOf_eq_of_sameCycle (mem_orbitOf.mp h).symm)
      have hx_b : x ∉ orbitOf σ b := fun h => hnb (orbitOf_eq_of_sameCycle (mem_orbitOf.mp h).symm)
      exact ⟨x, orbitOf_swap_outside σ hx_a hx_b⟩

lemma Ppoly_mul_swap_disjoint (m n : ℕ) (σ : G m) {a b : Fin m}
    (hns : ¬ σ.SameCycle a b) :
    Ppoly n (σ * Equiv.swap a b) =
      powSumPoly n ((orbitOf σ a).card + (orbitOf σ b).card) *
        ∏ E ∈ ((orbits σ).erase (orbitOf σ a)).erase (orbitOf σ b), powSumPoly n E.card := by
  unfold Ppoly
  rw [orbits_mul_swap_disjoint σ hns]
  have hdisj : Disjoint (orbitOf σ a) (orbitOf σ b) :=
    orbitOf_disjoint_of_ne (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      (fun h => hns (orbitOf_eq_iff.mp h))
  have hnotin : orbitOf σ a ∪ orbitOf σ b ∉ ((orbits σ).erase (orbitOf σ a)).erase (orbitOf σ b) := by
    intro hmem
    have hmem' : orbitOf σ a ∪ orbitOf σ b ∈ orbits σ :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hne : orbitOf σ a ∪ orbitOf σ b ≠ orbitOf σ a :=
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1
    have hd := orbitOf_disjoint_of_ne hmem' (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hne
    exact Finset.disjoint_left.mp hd (Finset.mem_union_left _ (self_mem_orbitOf σ a)) (self_mem_orbitOf σ a)
  rw [Finset.prod_insert hnotin, Finset.card_union_of_disjoint hdisj]

lemma orbits_mul_swap_sameCycle {n : ℕ} (σ : G n) {a b : Fin n} (hab : a ≠ b)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < (orbitOf σ a).card) (hb_eq : (σ ^ r) a = b) :
    let m := (orbitOf σ a).card
    let D₁ := insert a ((Finset.Ico (r + 1) m).image (fun t => (σ ^ t) a))
    let D₂ := (Finset.Icc 1 r).image (fun t => (σ ^ t) a)
    D₁.card = m - r ∧ D₂.card = r ∧ D₁ ≠ D₂ ∧
    D₁ ∉ (orbits σ).erase (orbitOf σ a) ∧ D₂ ∉ (orbits σ).erase (orbitOf σ a) ∧
    orbits (σ * Equiv.swap a b) = insert D₁ (insert D₂ ((orbits σ).erase (orbitOf σ a))) := by
  intro m D₁ D₂
  set σ' := σ * Equiv.swap a b
  have hpa := orbit_pow_bijection σ a
  have ha_orb : orbitOf σ b = orbitOf σ a :=
    orbitOf_eq_of_sameCycle ⟨(r : ℤ), by change (σ ^ (r : ℤ)) a = b; rw [zpow_natCast]; exact hb_eq⟩ |>.symm
  -- Cardinality of D₁ and D₂
  have hD₁_notin : a ∉ (Finset.Ico (r + 1) m).image (fun t => (σ ^ t) a) := by
    intro hmem
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hmem
    have ht1 := (Finset.mem_Ico.mp ht).1
    have ht2 := (Finset.mem_Ico.mp ht).2
    have := hpa.1 t 0 ht2 (by omega) (by simpa using hteq)
    omega
  have hD₁_card : D₁.card = m - r := by
    dsimp [D₁]
    rw [Finset.card_insert_of_notMem hD₁_notin, Finset.card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro x hx y hy hxy
      exact hpa.1 x y (Finset.mem_Ico.mp hx).2 (Finset.mem_Ico.mp hy).2 hxy
  have hD₂_card : D₂.card = r := by
    dsimp [D₂]
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro x hx y hy hxy
      exact hpa.1 x y (by have := (Finset.mem_Icc.mp hx).2; omega)
        (by have := (Finset.mem_Icc.mp hy).2; omega) hxy
  have hD_disj : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.mp hx2
    have ht2_1 := (Finset.mem_Icc.mp ht2).1
    have ht2_2 := (Finset.mem_Icc.mp ht2).2
    rcases Finset.mem_insert.mp hx1 with h0 | hx1'
    · have := hpa.1 t2 0 (by omega) (by omega) (by simpa using h0)
      omega
    · obtain ⟨t1, ht1, hteq⟩ := Finset.mem_image.mp hx1'
      have := hpa.1 t1 t2 (Finset.mem_Ico.mp ht1).2 (by omega) hteq
      have := (Finset.mem_Ico.mp ht1).1
      omega
  have hD_union : D₁ ∪ D₂ = orbitOf σ a := by
    rw [hpa.2.2]
    ext x
    simp only [Finset.mem_union, D₁, D₂, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico,
      Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ((rfl | ⟨t, ⟨_, htm⟩, rfl⟩) | ⟨t, ⟨_, htr⟩, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨t, htm, rfl⟩
      · exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, htm, rfl⟩
      by_cases ht0 : t = 0
      · left; left; simp [ht0]
      · by_cases htr : t ≤ r
        · right; exact ⟨t, ⟨by omega, htr⟩, rfl⟩
        · left; right; exact ⟨t, ⟨by omega, htm⟩, rfl⟩
  have hD₁_ne_D₂ : D₁ ≠ D₂ := by
    intro h
    have : a ∈ D₂ := h ▸ Finset.mem_insert_self a _
    exact Finset.disjoint_left.mp hD_disj (Finset.mem_insert_self a _) this
  have hD₁_notin_orb : D₁ ∉ (orbits σ).erase (orbitOf σ a) := by
    intro hmem
    have hmem' := Finset.mem_of_mem_erase hmem
    have hne := (Finset.mem_erase.mp hmem).1
    have hd := orbitOf_disjoint_of_ne hmem' (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hne
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self a _) (self_mem_orbitOf σ a)
  have hD₂_notin_orb : D₂ ∉ (orbits σ).erase (orbitOf σ a) := by
    intro hmem
    have hmem' := Finset.mem_of_mem_erase hmem
    have hne := (Finset.mem_erase.mp hmem).1
    have hd := orbitOf_disjoint_of_ne hmem' (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hne
    have hb_in_D₂ : b ∈ D₂ := Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, hb_eq⟩
    have hb_in_C : b ∈ orbitOf σ a := by rw [← hD_union]; exact Finset.mem_union_right _ hb_in_D₂
    exact Finset.disjoint_left.mp hd hb_in_D₂ hb_in_C
  -- Now prove orbitOf σ' a = D₁ and orbitOf σ' b = D₂
  have hstep1 : ∀ t : ℕ, 1 ≤ t → t ≤ m - r → (σ' ^ t) a = (σ ^ (r + t)) a := by
    intro t h1 hle
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        rw [Nat.zero_add, pow_one]
        dsimp only [σ']
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, ← hb_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
      | succ t =>
        have ht1 : 1 ≤ t + 1 := by omega
        have htle : t + 1 ≤ m - r := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih ht1 htle]
        have hidx_lt : r + (t + 1) < m := by omega
        have hne_a : (σ ^ (r + (t + 1))) a ≠ a := by
          intro h; have := hpa.1 (r + (t + 1)) 0 hidx_lt (by omega) (by simpa using h); omega
        have hne_b : (σ ^ (r + (t + 1))) a ≠ b := by
          intro h; rw [← hb_eq] at h
          have := hpa.1 (r + (t + 1)) r hidx_lt hrlt h; omega
        change σ (Equiv.swap a b ((σ ^ (r + (t + 1))) a)) = (σ ^ (r + (t + 1 + 1))) a
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Equiv.Perm.mul_apply, ← pow_succ', add_assoc]
  have hstep2 : ∀ t : ℕ, 1 ≤ t → t ≤ r → (σ' ^ t) b = (σ ^ t) a := by
    intro t h1 hle
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        simp [σ', Equiv.swap_apply_right]
      | succ t =>
        have ht1 : 1 ≤ t + 1 := by omega
        have htle : t + 1 ≤ r := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih ht1 htle]
        have hidx_lt : t + 1 < m := by omega
        have hne_a : (σ ^ (t + 1)) a ≠ a := by
          intro h; have := hpa.1 (t + 1) 0 hidx_lt (by omega) (by simpa using h); omega
        have hne_b : (σ ^ (t + 1)) a ≠ b := by
          intro h; rw [← hb_eq] at h
          have := hpa.1 (t + 1) r hidx_lt hrlt h; omega
        change σ (Equiv.swap a b ((σ ^ (t + 1)) a)) = (σ ^ (t + 1 + 1)) a
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hD₁_sub : D₁ ⊆ orbitOf σ' a := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · rw [hxa]; exact self_mem_orbitOf σ' a
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
      have ht1 := (Finset.mem_Ico.mp ht).1
      have ht2 := (Finset.mem_Ico.mp ht).2
      have hrew : (σ ^ t) a = (σ' ^ (t - r)) a := by
        rw [hstep1 (t - r) (by omega) (by omega), show r + (t - r) = t by omega]
      rw [hrew]
      exact mem_orbitOf.mpr ⟨((t - r : ℕ) : ℤ), by change (σ' ^ ((t - r : ℕ) : ℤ)) a = _; rw [zpow_natCast]⟩
  have hD₂_sub : D₂ ⊆ orbitOf σ' b := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have ht1 := (Finset.mem_Icc.mp ht).1
    have ht2 := (Finset.mem_Icc.mp ht).2
    rw [← hstep2 t ht1 ht2]
    exact mem_orbitOf.mpr ⟨(t : ℤ), by change (σ' ^ (t : ℤ)) b = _; rw [zpow_natCast]⟩
  have hper1 : (σ' ^ (m - r)) a = a := by
    rw [hstep1 (m - r) (by omega) le_rfl, show r + (m - r) = m by omega, hpa.2.1]
  have hper2 : (σ' ^ r) b = b := by
    rw [hstep2 r hr1 le_rfl, hb_eq]
  have horb1_sub : orbitOf σ' a ⊆ D₁ := by
    intro y hy
    obtain ⟨t, rfl⟩ := sameCycle_exists_nat (mem_orbitOf.mp hy)
    have hmod : (σ' ^ t) a = (σ' ^ (t % (m - r))) a := by
      have hdiv : ∀ q s : ℕ, (σ' ^ (q * (m - r) + s)) a = (σ' ^ s) a := by
        intro q s
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, add_assoc, add_comm (m - r) s, ← add_assoc, pow_add,
            Equiv.Perm.mul_apply, hper1, ih]
      have := hdiv (t / (m - r)) (t % (m - r))
      rw [mul_comm, Nat.div_add_mod] at this
      exact this
    rw [hmod]
    set s := t % (m - r)
    have hs : s < m - r := Nat.mod_lt t (by omega)
    by_cases hs0 : s = 0
    · simp [hs0, D₁]
    · rw [hstep1 s (by omega) hs.le]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
  have horb2_sub : orbitOf σ' b ⊆ D₂ := by
    intro y hy
    obtain ⟨t, rfl⟩ := sameCycle_exists_nat (mem_orbitOf.mp hy)
    have hmod : (σ' ^ t) b = (σ' ^ (t % r)) b := by
      have hdiv : ∀ q s : ℕ, (σ' ^ (q * r + s)) b = (σ' ^ s) b := by
        intro q s
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, add_assoc, add_comm r s, ← add_assoc, pow_add,
            Equiv.Perm.mul_apply, hper2, ih]
      have := hdiv (t / r) (t % r)
      rw [mul_comm, Nat.div_add_mod] at this
      exact this
    rw [hmod]
    set s := t % r
    have hs : s < r := Nat.mod_lt t (by omega)
    by_cases hs0 : s = 0
    · simp only [hs0, pow_zero, Equiv.Perm.one_apply]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, hb_eq⟩
    · rw [hstep2 s (by omega) hs.le]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, hs.le⟩, rfl⟩
  have horb1_eq : orbitOf σ' a = D₁ := Finset.Subset.antisymm horb1_sub hD₁_sub
  have horb2_eq : orbitOf σ' b = D₂ := Finset.Subset.antisymm horb2_sub hD₂_sub
  refine ⟨hD₁_card, hD₂_card, hD₁_ne_D₂, hD₁_notin_orb, hD₂_notin_orb, ?_⟩
  ext S
  simp only [Finset.mem_insert, Finset.mem_erase, orbits, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ orbitOf σ a
    · rw [← hD_union] at hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · left; rw [← horb1_eq] at hx1 ⊢
        exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx1).symm
      · right; left; rw [← horb2_eq] at hx2 ⊢
        exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx2).symm
    · right; right
      have hxb : x ∉ orbitOf σ b := by rwa [ha_orb]
      rw [orbitOf_swap_outside σ hx hxb]
      refine ⟨fun h => hx (h ▸ self_mem_orbitOf σ x), x, rfl⟩
  · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
    · exact ⟨a, horb1_eq⟩
    · exact ⟨b, horb2_eq⟩
    · have hxa : x ∉ orbitOf σ a := fun h => hne (orbitOf_eq_of_sameCycle (mem_orbitOf.mp h).symm)
      have hxb : x ∉ orbitOf σ b := by rwa [ha_orb]
      exact ⟨x, orbitOf_swap_outside σ hxa hxb⟩

lemma Ppoly_mul_swap_sameCycle (m n : ℕ) (σ : G m) {a b : Fin m} (hab : a ≠ b)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < (orbitOf σ a).card) (hb_eq : (σ ^ r) a = b) :
    Ppoly n (σ * Equiv.swap a b) =
      powSumPoly n r * powSumPoly n ((orbitOf σ a).card - r) *
        ∏ E ∈ (orbits σ).erase (orbitOf σ a), powSumPoly n E.card := by
  have h := orbits_mul_swap_sameCycle σ hab hr1 hrlt hb_eq
  obtain ⟨hcard1, hcard2, hne12, hnotin1, hnotin2, horb⟩ := h
  unfold Ppoly
  rw [horb]
  have hnot1 : (insert a ((Finset.Ico (r + 1) (orbitOf σ a).card).image (fun t => (σ ^ t) a))) ∉
      insert ((Finset.Icc 1 r).image (fun t => (σ ^ t) a)) ((orbits σ).erase (orbitOf σ a)) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne12, hnotin1⟩
  rw [Finset.prod_insert hnot1, Finset.prod_insert hnotin2, hcard1, hcard2]
  ring

private lemma orbitOf_eq_of_mem_orbits {n : ℕ} {σ : G n} {C : Finset (Fin n)} {x : Fin n}
    (hC : C ∈ orbits σ) (hx : x ∈ C) : orbitOf σ x = C := by
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hC
  rw [← hu] at hx ⊢
  exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hx).symm

lemma sum_Ppoly_mul_swap (n : ℕ) (σ : G n) :
    ∑ p ∈ offDiagPairs n, Ppoly n (σ * Equiv.swap p.1 p.2) =
      (∑ C ∈ orbits σ, ∑ D ∈ (orbits σ).erase C,
          ((C.card : ℝ) * (D.card : ℝ)) •
            (powSumPoly n (C.card + D.card) *
              ∏ E ∈ ((orbits σ).erase C).erase D, powSumPoly n E.card)) +
      (∑ C ∈ orbits σ, ∑ r ∈ Finset.Ico 1 C.card,
          (C.card : ℝ) •
            (powSumPoly n r * powSumPoly n (C.card - r) *
              ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (offDiagPairs n) (fun p => ¬ σ.SameCycle p.1 p.2)]
  congr 1
  · have hEq : (offDiagPairs n).filter (fun p => ¬ σ.SameCycle p.1 p.2) =
        (orbits σ).biUnion fun C => ((orbits σ).erase C).biUnion fun D => C ×ˢ D := by
      ext ⟨a, b⟩
      simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_product]
      constructor
      · rintro ⟨_, hns⟩
        have hne : orbitOf σ b ≠ orbitOf σ a := fun h => hns (orbitOf_eq_iff.mp h).symm
        exact ⟨orbitOf σ a, Finset.mem_image_of_mem _ (Finset.mem_univ a),
          orbitOf σ b, ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩,
          self_mem_orbitOf σ a, self_mem_orbitOf σ b⟩
      · rintro ⟨C, hC, D, ⟨hDC, hD⟩, ha, hb⟩
        have ha_eq : orbitOf σ a = C := orbitOf_eq_of_mem_orbits hC ha
        have hb_eq : orbitOf σ b = D := orbitOf_eq_of_mem_orbits hD hb
        have hns : ¬ σ.SameCycle a b := fun hs =>
          hDC (by rw [← hb_eq, ← ha_eq, orbitOf_eq_of_sameCycle hs])
        exact ⟨fun hab => hns (hab ▸ Equiv.Perm.SameCycle.rfl), hns⟩
    have hdisj1 : (orbits σ : Set (Finset (Fin n))).PairwiseDisjoint
        (fun C => ((orbits σ).erase C).biUnion fun D => C ×ˢ D) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨D₁, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨D₂, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      exact Finset.disjoint_left.mp (orbitOf_disjoint_of_ne hC₁ hC₂ hne)
        (Finset.mem_product.mp hp1').1 (Finset.mem_product.mp hp2').1
    have hdisj2 : ∀ C ∈ orbits σ, (((orbits σ).erase C : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
        (fun D => C ×ˢ D) := by
      intro C _ D₁ hD₁ D₂ hD₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact Finset.disjoint_left.mp
        (orbitOf_disjoint_of_ne (Finset.mem_of_mem_erase hD₁) (Finset.mem_of_mem_erase hD₂) hne)
        (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
    rw [hEq, Finset.sum_biUnion hdisj1]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.sum_biUnion (hdisj2 C hC)]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDC : D ≠ C := (Finset.mem_erase.mp hD).1
    have hD_orb : D ∈ orbits σ := Finset.mem_of_mem_erase hD
    have hconst : ∀ p ∈ C ×ˢ D, Ppoly n (σ * Equiv.swap p.1 p.2) =
        powSumPoly n (C.card + D.card) * ∏ E ∈ ((orbits σ).erase C).erase D, powSumPoly n E.card := by
      intro p hp
      have ha_eq : orbitOf σ p.1 = C := orbitOf_eq_of_mem_orbits hC (Finset.mem_product.mp hp).1
      have hb_eq : orbitOf σ p.2 = D := orbitOf_eq_of_mem_orbits hD_orb (Finset.mem_product.mp hp).2
      have hns : ¬ σ.SameCycle p.1 p.2 := fun hs =>
        hDC (by rw [← hb_eq, ← ha_eq, orbitOf_eq_of_sameCycle hs])
      rw [Ppoly_mul_swap_disjoint n n σ hns, ha_eq, hb_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product]
    simp only [nsmul_eq_mul, Nat.cast_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]
  · have hbij : ∑ p ∈ (offDiagPairs n).filter (fun p => ¬ ¬ σ.SameCycle p.1 p.2),
        Ppoly n (σ * Equiv.swap p.1 p.2) =
        ∑ C ∈ orbits σ, ∑ r ∈ Finset.Ico 1 C.card, ∑ _a ∈ C,
          powSumPoly n r * powSumPoly n (C.card - r) *
            ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card := by
      have hLHS : ∑ C ∈ orbits σ, ∑ r ∈ Finset.Ico 1 C.card, ∑ _a ∈ C,
          powSumPoly n r * powSumPoly n (C.card - r) *
            ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card =
          ∑ x ∈ ((orbits σ).sigma fun C => (Finset.Ico 1 C.card).sigma fun _ => C),
            powSumPoly n x.2.1 * powSumPoly n (x.1.card - x.2.1) *
              ∏ E ∈ (orbits σ).erase x.1, powSumPoly n E.card := by
        simp_rw [Finset.sum_sigma']
      rw [hLHS]
      symm
      refine Finset.sum_bij (fun x _ => (x.2.2, (σ ^ x.2.1) x.2.2))
        (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ h => ?_)
        (fun p hp => ?_)
        (fun x hx => ?_)
      · obtain ⟨hC, hx2⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hr, ha⟩ := Finset.mem_sigma.mp hx2
        have ha_eq : orbitOf σ x.2.2 = x.1 := orbitOf_eq_of_mem_orbits hC ha
        have hpa := orbit_pow_bijection σ x.2.2
        rw [ha_eq] at hpa
        have hne : x.2.2 ≠ (σ ^ x.2.1) x.2.2 := by
          intro h
          have := hpa.1 x.2.1 0 (Finset.mem_Ico.mp hr).2 (orbitOf_card_pos σ hC) (by simpa using h.symm)
          have := (Finset.mem_Ico.mp hr).1; omega
        have hsc : σ.SameCycle x.2.2 ((σ ^ x.2.1) x.2.2) :=
          ⟨(x.2.1 : ℤ), by change (σ ^ (x.2.1 : ℤ)) x.2.2 = _; rw [zpow_natCast]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, not_not.mpr hsc⟩
      · obtain ⟨hC₁, hx₁'⟩ := Finset.mem_sigma.mp hx₁
        obtain ⟨hr₁, ha₁⟩ := Finset.mem_sigma.mp hx₁'
        obtain ⟨hC₂, hx₂'⟩ := Finset.mem_sigma.mp hx₂
        obtain ⟨hr₂, ha₂⟩ := Finset.mem_sigma.mp hx₂'
        have ha_eq : x₁.2.2 = x₂.2.2 := (Prod.mk.inj h).1
        have hb_eq : (σ ^ x₁.2.1) x₁.2.2 = (σ ^ x₂.2.1) x₂.2.2 := (Prod.mk.inj h).2
        have hC1_eq : orbitOf σ x₁.2.2 = x₁.1 := orbitOf_eq_of_mem_orbits hC₁ ha₁
        have hC2_eq : orbitOf σ x₂.2.2 = x₂.1 := orbitOf_eq_of_mem_orbits hC₂ ha₂
        have hC_eq : x₁.1 = x₂.1 := by rw [← hC1_eq, ← hC2_eq, ha_eq]
        have hpa := orbit_pow_bijection σ x₁.2.2
        rw [hC1_eq] at hpa
        rw [← ha_eq] at hb_eq
        have hr_eq : x₁.2.1 = x₂.2.1 :=
          hpa.1 x₁.2.1 x₂.2.1 (Finset.mem_Ico.mp hr₁).2 (by rw [hC_eq]; exact (Finset.mem_Ico.mp hr₂).2) hb_eq
        exact Sigma.ext hC_eq (heq_of_eq (Sigma.ext hr_eq (heq_of_eq ha_eq)))
      · obtain ⟨hp_off, hsc⟩ := Finset.mem_filter.mp hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_off).2
        have hsc' : σ.SameCycle p.1 p.2 := not_not.mp hsc
        have hpa := orbit_pow_bijection σ p.1
        have hp2 : p.2 ∈ orbitOf σ p.1 := mem_orbitOf.mpr hsc'
        rw [hpa.2.2] at hp2
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hp2
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; simp at hreq; exact hne hreq
        have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
        refine ⟨⟨orbitOf σ p.1, ⟨r, p.1⟩⟩, ?_, Prod.ext rfl hreq⟩
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_Ico.mpr ⟨hrpos, Finset.mem_range.mp hr⟩, self_mem_orbitOf σ p.1⟩
      · obtain ⟨hC, hx2⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hr, ha⟩ := Finset.mem_sigma.mp hx2
        have ha_eq : orbitOf σ x.2.2 = x.1 := orbitOf_eq_of_mem_orbits hC ha
        have hpa := orbit_pow_bijection σ x.2.2
        rw [ha_eq] at hpa
        have hne : x.2.2 ≠ (σ ^ x.2.1) x.2.2 := by
          intro h
          have := hpa.1 x.2.1 0 (Finset.mem_Ico.mp hr).2 (orbitOf_card_pos σ hC) (by simpa using h.symm)
          have := (Finset.mem_Ico.mp hr).1; omega
        have hrlt : x.2.1 < (orbitOf σ x.2.2).card := by rw [ha_eq]; exact (Finset.mem_Ico.mp hr).2
        rw [Ppoly_mul_swap_sameCycle n n σ hne (Finset.mem_Ico.mp hr).1 hrlt rfl, ha_eq]
    rw [hbij]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.sum_const, MvPolynomial.smul_eq_C_mul]

/-! ### Part 3: Euler derivations `D_op`, degree-squared operator `E_op`, and eigenvalue formula -/

def D_op {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.X i * MvPolynomial.pderiv i p

def E_op {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, D_op i (D_op i p)

lemma D_op_add {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    D_op i (p + q) = D_op i p + D_op i q := by
  simp [D_op, mul_add]

lemma D_op_sub {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    D_op i (p - q) = D_op i p - D_op i q := by
  simp [D_op, mul_sub]

lemma D_op_smul {n : ℕ} (i : Fin n) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    D_op i (c • p) = c • D_op i p := by
  simp [D_op]

lemma D_op_sum {ι : Type*} {n : ℕ} (i : Fin n) (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ) :
    D_op i (∑ j ∈ s, f j) = ∑ j ∈ s, D_op i (f j) := by
  simp [D_op, map_sum, Finset.mul_sum]

lemma D_op_mul {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    D_op i (p * q) = D_op i p * q + p * D_op i q := by
  unfold D_op
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma D_op_prod {ι : Type*} [DecidableEq ι] {n : ℕ} (i : Fin n) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    D_op i (∏ j ∈ s, f j) = ∑ j ∈ s, D_op i (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp [D_op]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, D_op_mul, ih, Finset.sum_insert hx, Finset.erase_insert hx,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hxj : x ≠ j := fun h => hx (h ▸ hj)
    rw [Finset.erase_insert_of_ne hxj, Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
    ring

lemma D_op_X {n : ℕ} (i j : Fin n) :
    D_op i (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) = if i = j then MvPolynomial.X i else 0 := by
  unfold D_op
  rw [MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma D_op_X_pow {n : ℕ} (i j : Fin n) (k : ℕ) :
    D_op i ((MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ k) =
      if i = j then (k : ℝ) • (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k else 0 := by
  cases k with
  | zero => simp [D_op]
  | succ k =>
    unfold D_op
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    simp only [Nat.add_sub_cancel]
    by_cases h : i = j
    · subst h
      simp only [Pi.single_eq_same, mul_one, ↓reduceIte, MvPolynomial.smul_eq_C_mul, map_natCast]
      rw [pow_succ']
      ring
    · simp [h]

lemma D_op_powSumPoly {n : ℕ} (i : Fin n) (k : ℕ) :
    D_op i (powSumPoly n k) = (k : ℝ) • (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k := by
  unfold powSumPoly
  rw [D_op_sum]
  simp_rw [D_op_X_pow]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp

lemma D_op_monomial {n : ℕ} (i : Fin n) (s : Fin n →₀ ℕ) (a : ℝ) :
    D_op i (MvPolynomial.monomial s a) = MvPolynomial.monomial s ((s i : ℝ) * a) := by
  unfold D_op
  rw [MvPolynomial.pderiv_monomial]
  by_cases h0 : s i = 0
  · simp [h0]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_comm a]
    refine congrArg (fun d => MvPolynomial.monomial d ((s i : ℝ) * a)) ?_
    refine Finsupp.ext fun j => ?_
    change (Finsupp.single i 1 : Fin n →₀ ℕ) j + (s j - (Finsupp.single i 1 : Fin n →₀ ℕ) j) = s j
    by_cases hij : i = j
    · subst hij; simp only [Finsupp.single_eq_same]; omega
    · simp only [Finsupp.single_eq_of_ne (Ne.symm hij)]; omega

lemma coeff_D_op {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (D_op i p).coeff m = (m i : ℝ) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [D_op_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring
  | add p q hp hq =>
    have hadd : ∀ u v : MvPolynomial (Fin n) ℝ, (u + v).coeff m = u.coeff m + v.coeff m :=
      fun u v => (MvPolynomial.lcoeff ℝ m).map_add u v
    rw [D_op_add, hadd, hadd, hp, hq]
    ring

lemma coeff_E_op {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (E_op p).coeff m = (∑ i : Fin n, (m i : ℝ) ^ 2) * p.coeff m := by
  unfold E_op
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_D_op]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma E_op_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    E_op (p * q) = E_op p * q + (2 : ℝ) • (∑ i : Fin n, D_op i p * D_op i q) + p * E_op q := by
  unfold E_op
  simp_rw [D_op_mul, D_op_add, D_op_mul]
  rw [Finset.sum_mul, Finset.mul_sum, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin n) ℝ) = 2 := map_ofNat _ 2
  rw [h2]; ring

lemma E_op_Δpoly (n : ℕ) :
    E_op (Δpoly n) = (∑ i : Fin n, (i.1 : ℝ) ^ 2) • Δpoly n := by
  ext m
  rw [coeff_E_op, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases h0 : (Δpoly n).coeff m = 0
  · simp [h0]
  · congr 1
    -- Any nonzero monomial m of Δpoly n is a permutation of (n - 1 - j)
    have hΔ : Δpoly n = aPoly n (fun j : Fin n => n - 1 - j.1) := rfl
    rw [hΔ] at h0
    have hm_eq : m = toFinsupp (fun i => m i) := by ext i; rfl
    rw [hm_eq, coeff_aPoly_monomial] at h0
    have hex : ∃ τ : Equiv.Perm (Fin n), (fun j : Fin n => n - 1 - j.1) ∘ τ = fun i => m i := by
      by_contra hall
      push Not at hall
      apply h0
      refine Finset.sum_eq_zero fun τ _ => by simp [hall τ]
    obtain ⟨τ, hτ⟩ := hex
    have hm_val : ∀ i : Fin n, m i = n - 1 - (τ i).1 := fun i => (congrFun hτ i).symm
    simp_rw [hm_val]
    have h1 := Equiv.sum_comp τ (fun j : Fin n => ((n - 1 - j.1 : ℕ) : ℝ) ^ 2)
    rw [h1]
    have h2 := Equiv.sum_comp (revPerm n) (fun j : Fin n => (j.1 : ℝ) ^ 2)
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [revPerm, Equiv.coe_fn_mk, Fin.val_rev]
    congr 2; omega

lemma D_op_vandermonde_cross (n k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) • ∑ i : Fin n, D_op i (Δpoly n) * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k =
      Δpoly n * (((2 * (n : ℝ) - 1 - (k : ℝ)) • powSumPoly n k) +
        ∑ r ∈ Finset.Ico 1 k, powSumPoly n r * powSumPoly n (k - r)) := by
  let V : MvPolynomial (Fin n) ℝ :=
    ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (MvPolynomial.X b - MvPolynomial.X a)
  have hΔV : Δpoly n = ((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) • V := by
    apply MvPolynomial.funext
    intro z
    rw [eval_Δpoly, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rw [vandermondeRev_eq_sign_mul, Matrix.det_vandermonde]
    congr 1
    dsimp [V]
    simp only [map_prod, map_sub, MvPolynomial.eval_X]
  -- Write V as product over ordered pairs P = { (a, b) | a < b }
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hVP : V = ∏ p ∈ P, (MvPolynomial.X p.2 - MvPolynomial.X p.1) := by
    dsimp [V, P]
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2))
      (fun x hx => by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hx).2⟩)
      (fun x₁ _ x₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
      (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Compute ∑ i, D_op i V * X i ^ k
  have hDV : ∑ i : Fin n, D_op i V * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k =
      V * ∑ p ∈ P, ∑ r ∈ Finset.range (k + 1),
        (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X p.1) ^ (k - r) := by
    have hstep1 : ∀ i : Fin n,
        D_op i V * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k =
        ∑ p ∈ P,
          ((if i = p.2 then (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ (k + 1) else 0) -
           (if i = p.1 then (MvPolynomial.X p.1 : MvPolynomial (Fin n) ℝ) ^ (k + 1) else 0)) *
          ∏ q ∈ P.erase p, (MvPolynomial.X q.2 - MvPolynomial.X q.1) := by
      intro i
      rw [hVP, D_op_prod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [D_op_sub, D_op_X, D_op_X]
      have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      by_cases hi2 : i = p.2
      · subst hi2
        simp only [↓reduceIte, hne.symm, sub_zero]
        rw [pow_succ']
        ring
      · by_cases hi1 : i = p.1
        · subst hi1
          simp only [hi2, ↓reduceIte, zero_sub]
          rw [pow_succ']
          ring
        · simp [hi2, hi1]
    simp_rw [hstep1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hgeom : (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ (k + 1) - (MvPolynomial.X p.1) ^ (k + 1) =
        (MvPolynomial.X p.2 - MvPolynomial.X p.1) *
          ∑ r ∈ Finset.range (k + 1),
            (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X p.1) ^ (k - r) := by
      have h := geom_sum₂_mul (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) (MvPolynomial.X p.1) (k + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [mul_comm, ← h]
    have hmul_prod : (MvPolynomial.X p.2 - MvPolynomial.X p.1) *
        ∏ q ∈ P.erase p, (MvPolynomial.X q.2 - MvPolynomial.X q.1) = V := by
      rw [Finset.mul_prod_erase P (fun q => (MvPolynomial.X q.2 - MvPolynomial.X q.1)) hp, ← hVP]
    rw [hgeom]
    calc (MvPolynomial.X p.2 - MvPolynomial.X p.1) *
            (∑ r ∈ Finset.range (k + 1),
              (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X p.1) ^ (k - r)) *
            ∏ q ∈ P.erase p, (MvPolynomial.X q.2 - MvPolynomial.X q.1)
        = ((MvPolynomial.X p.2 - MvPolynomial.X p.1) *
            ∏ q ∈ P.erase p, (MvPolynomial.X q.2 - MvPolynomial.X q.1)) *
            ∑ r ∈ Finset.range (k + 1),
              (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X p.1) ^ (k - r) := by ring
      _ = V * ∑ r ∈ Finset.range (k + 1),
            (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X p.1) ^ (k - r) := by
          rw [hmul_prod]
  -- Now double the sum over P: 2 * ∑_{p ∈ P} f p = ∑_{a, b} f (a, b) - ∑_a f (a, a)
  let f : Fin n → Fin n → MvPolynomial (Fin n) ℝ := fun a b =>
    ∑ r ∈ Finset.range (k + 1), (MvPolynomial.X b : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X a) ^ (k - r)
  have hf_sym : ∀ a b : Fin n, f a b = f b a := by
    intro a b
    dsimp [f]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : k + 1 - 1 - r = k - r := by omega
    have h2 : k - (k - r) = r := by omega
    rw [h1, h2, mul_comm]
  have hdouble : (2 : ℝ) • (∑ p ∈ P, f p.1 p.2) =
      (∑ a : Fin n, ∑ b : Fin n, f a b) - ∑ a : Fin n, f a a := by
    have hsplit : ∑ p : Fin n × Fin n, f p.1 p.2 =
        (∑ p ∈ P, f p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p.1 p.2) := by
      have h1 : ∑ p : Fin n × Fin n, f p.1 p.2 =
          (∑ p ∈ P, f p.1 p.2) + ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), f p.1 p.2 :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1, add_assoc]
      congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2))
        (fun p : Fin n × Fin n => p.2 < p.1) (fun p => f p.1 p.2)).symm
      rw [h2]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨not_lt.mpr h.le, h⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) (not_lt.mp h1),
          fun h => ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩⟩
    have hswap_sum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p.1 p.2 =
        ∑ p ∈ P, f p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        (fun p _ => hf_sym p.1 p.2)
    have hdiag_sum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p.1 p.2 =
        ∑ a : Fin n, f a a := by
      symm
      refine Finset.sum_bij (fun a _ => (a, a))
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).1)
        (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ => rfl)
    rw [Fintype.sum_prod_type] at hsplit
    rw [hswap_sum, hdiag_sum] at hsplit
    rw [hsplit]
    rw [MvPolynomial.smul_eq_C_mul]
    have h2 : (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin n) ℝ) = 2 := map_ofNat _ 2
    rw [h2]; ring
  have htot_f : ∑ a : Fin n, ∑ b : Fin n, f a b =
      (2 * (n : ℝ)) • powSumPoly n k + ∑ r ∈ Finset.Ico 1 k, powSumPoly n r * powSumPoly n (k - r) := by
    have h1 : ∑ a : Fin n, ∑ b : Fin n, f a b =
        ∑ r ∈ Finset.range (k + 1), powSumPoly n r * powSumPoly n (k - r) := by
      dsimp [f]
      have hstep : ∀ a : Fin n, ∑ b : Fin n, ∑ r ∈ Finset.range (k + 1),
          (MvPolynomial.X b : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X a) ^ (k - r) =
          ∑ r ∈ Finset.range (k + 1), ∑ b : Fin n,
            (MvPolynomial.X b : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X a) ^ (k - r) :=
        fun a => Finset.sum_comm
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold powSumPoly
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [h1, Finset.sum_range_succ]
    have hrange_k : ∑ r ∈ Finset.range k, powSumPoly n r * powSumPoly n (k - r) =
        powSumPoly n 0 * powSumPoly n k +
          ∑ r ∈ Finset.Ico 1 k, powSumPoly n r * powSumPoly n (k - r) := by
      have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [Nat.sub_zero]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hrange_k]
    have hp0 : powSumPoly n 0 = MvPolynomial.C (n : ℝ) := by
      unfold powSumPoly; simp [Finset.sum_const, nsmul_eq_mul]
    simp only [Nat.sub_self, hp0, MvPolynomial.smul_eq_C_mul]
    have h2n : (MvPolynomial.C (2 * (n : ℝ)) : MvPolynomial (Fin n) ℝ) = 2 * MvPolynomial.C (n : ℝ) := by
      rw [map_mul, map_ofNat]
    rw [h2n]; ring
  have hdiag_f : ∑ a : Fin n, f a a = ((k : ℝ) + 1) • powSumPoly n k := by
    dsimp [f]
    have hterm : ∀ a : Fin n,
        ∑ r ∈ Finset.range (k + 1),
          (MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X a) ^ (k - r) =
        ((k : ℝ) + 1) • (MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ k := by
      intro a
      have heq : ∀ r ∈ Finset.range (k + 1),
          (MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r * (MvPolynomial.X a) ^ (k - r) =
          (MvPolynomial.X a) ^ k := by
        intro r hr
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        MvPolynomial.smul_eq_C_mul]
      push_cast; simp
    simp_rw [hterm, ← Finset.smul_sum, powSumPoly]
  have hV_final : (2 : ℝ) • ∑ i : Fin n, D_op i V * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k =
      V * (((2 * (n : ℝ) - 1 - (k : ℝ)) • powSumPoly n k) +
        ∑ r ∈ Finset.Ico 1 k, powSumPoly n r * powSumPoly n (k - r)) := by
    rw [hDV, ← mul_smul_comm]
    congr 1
    change (2 : ℝ) • ∑ p ∈ P, f p.1 p.2 = _
    rw [hdouble, htot_f, hdiag_f]
    simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_add, map_mul, map_one]
    ring
  -- Multiply by sign (revPerm n) to convert V to Δpoly n
  rw [hΔV]
  simp_rw [D_op_smul, smul_mul_assoc, ← Finset.smul_sum, smul_comm (2 : ℝ), hV_final]

lemma E_op_Ppoly (n : ℕ) (σ : G n) :
    E_op (Ppoly n σ) =
      (∑ C ∈ orbits σ, (C.card : ℝ) ^ 2) • Ppoly n σ +
      ∑ C ∈ orbits σ, ∑ D ∈ (orbits σ).erase C,
        ((C.card : ℝ) * (D.card : ℝ)) •
          (powSumPoly n (C.card + D.card) *
            ∏ E ∈ ((orbits σ).erase C).erase D, powSumPoly n E.card) := by
  -- Compute D_op i (D_op i (Ppoly n σ)) for each i and sum over i
  have hD1 : ∀ i : Fin n, D_op i (Ppoly n σ) =
      ∑ C ∈ orbits σ, (C.card : ℝ) •
        ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ C.card *
          ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card) := by
    intro i
    unfold Ppoly
    rw [D_op_prod]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [D_op_powSumPoly, smul_mul_assoc]
  have hD2 : ∀ i : Fin n, D_op i (D_op i (Ppoly n σ)) =
      (∑ C ∈ orbits σ, ((C.card : ℝ) ^ 2) •
        ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ C.card *
          ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card)) +
      (∑ C ∈ orbits σ, ∑ D ∈ (orbits σ).erase C, ((C.card : ℝ) * (D.card : ℝ)) •
        ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (C.card + D.card) *
          ∏ E ∈ ((orbits σ).erase C).erase D, powSumPoly n E.card)) := by
    intro i
    rw [hD1 i, D_op_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [D_op_smul, D_op_mul, D_op_X_pow]
    simp only [↓reduceIte, smul_add, smul_mul_assoc, smul_smul]
    congr 1
    · rw [sq]
    · rw [D_op_prod, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [D_op_powSumPoly, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_add]
  unfold E_op
  simp_rw [hD2]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul]
    congr 1
    unfold Ppoly
    rw [← Finset.mul_prod_erase (orbits σ) (fun E => powSumPoly n E.card) hC]
    rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul]
    rfl

lemma E_op_Δpoly_mul_Ppoly (n : ℕ) (σ : G n) :
    E_op (Δpoly n * Ppoly n σ) =
      Δpoly n * (∑ p ∈ offDiagPairs n, Ppoly n (σ * Equiv.swap p.1 p.2)) +
      ((2 * (n : ℝ) - 1) * (n : ℝ) + ∑ i : Fin n, (i.1 : ℝ) ^ 2) • (Δpoly n * Ppoly n σ) := by
  rw [E_op_mul, E_op_Δpoly, E_op_Ppoly, sum_Ppoly_mul_swap]
  -- Evaluate the cross term: 2 • ∑ i, D_op i (Δpoly n) * D_op i (Ppoly n σ)
  have hcross : (2 : ℝ) • ∑ i : Fin n, D_op i (Δpoly n) * D_op i (Ppoly n σ) =
      (∑ C ∈ orbits σ, (C.card : ℝ) * (2 * (n : ℝ) - 1 - (C.card : ℝ))) • (Δpoly n * Ppoly n σ) +
      Δpoly n * ∑ C ∈ orbits σ, ∑ r ∈ Finset.Ico 1 C.card,
        (C.card : ℝ) •
          (powSumPoly n r * powSumPoly n (C.card - r) *
            ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card) := by
    have hD1 : ∀ i : Fin n, D_op i (Ppoly n σ) =
        ∑ C ∈ orbits σ, (C.card : ℝ) •
          ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ C.card *
            ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card) := by
      intro i; unfold Ppoly; rw [D_op_prod]
      refine Finset.sum_congr rfl fun C _ => by rw [D_op_powSumPoly, smul_mul_assoc]
    simp_rw [hD1, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hterm : (2 : ℝ) • ∑ i : Fin n, D_op i (Δpoly n) *
          ((C.card : ℝ) • ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ C.card *
            ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card)) =
        (C.card : ℝ) • (((2 : ℝ) • ∑ i : Fin n,
          D_op i (Δpoly n) * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ C.card) *
          ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card) := by
      simp_rw [mul_smul_comm, ← mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul, smul_mul_assoc,
        smul_comm (2 : ℝ)]
    rw [hterm, D_op_vandermonde_cross n C.card (orbitOf_card_pos σ hC)]
    rw [mul_assoc, add_mul, mul_add, smul_add, smul_mul_assoc]
    congr 1
    · rw [mul_smul_comm, smul_smul]
      congr 2
      unfold Ppoly
      rw [← Finset.mul_prod_erase (orbits σ) (fun E => powSumPoly n E.card) hC]
    · rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_smul_comm]
  rw [hcross]
  -- Cancel ∑ C.card^2 against - ∑ C.card^2 and use ∑ C.card = n
  have hsum_scalar :
      (∑ C ∈ orbits σ, (C.card : ℝ) * (2 * (n : ℝ) - 1 - (C.card : ℝ))) +
      (∑ C ∈ orbits σ, (C.card : ℝ) ^ 2) = (2 * (n : ℝ) - 1) * (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ C ∈ orbits σ,
        (C.card : ℝ) * (2 * (n : ℝ) - 1 - (C.card : ℝ)) + (C.card : ℝ) ^ 2 =
        (2 * (n : ℝ) - 1) * (C.card : ℝ) := fun C _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have htot : ∑ C ∈ orbits σ, (C.card : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_card_orbits σ
    rw [htot]
  rw [mul_add, mul_add, smul_mul_assoc, mul_smul_comm]
  have hcomb : (∑ i : Fin n, (i.1 : ℝ) ^ 2) • (Δpoly n * Ppoly n σ) +
      (∑ C ∈ orbits σ, (C.card : ℝ) * (2 * (n : ℝ) - 1 - (C.card : ℝ))) • (Δpoly n * Ppoly n σ) +
      (∑ C ∈ orbits σ, (C.card : ℝ) ^ 2) • (Δpoly n * Ppoly n σ) =
      ((2 * (n : ℝ) - 1) * (n : ℝ) + ∑ i : Fin n, (i.1 : ℝ) ^ 2) • (Δpoly n * Ppoly n σ) := by
    rw [← add_smul, ← add_smul]
    congr 1; linarith
  -- Rearrange the sum of 5 terms
  set T_merge := Δpoly n * ∑ C ∈ orbits σ, ∑ D ∈ (orbits σ).erase C,
    ((C.card : ℝ) * (D.card : ℝ)) •
      (powSumPoly n (C.card + D.card) *
        ∏ E ∈ ((orbits σ).erase C).erase D, powSumPoly n E.card)
  set T_split := Δpoly n * ∑ C ∈ orbits σ, ∑ r ∈ Finset.Ico 1 C.card,
    (C.card : ℝ) •
      (powSumPoly n r * powSumPoly n (C.card - r) *
        ∏ E ∈ (orbits σ).erase C, powSumPoly n E.card)
  set S1 := (∑ i : Fin n, (i.1 : ℝ) ^ 2) • (Δpoly n * Ppoly n σ)
  set S2 := (∑ C ∈ orbits σ, (C.card : ℝ) * (2 * (n : ℝ) - 1 - (C.card : ℝ))) • (Δpoly n * Ppoly n σ)
  set S3 := (∑ C ∈ orbits σ, (C.card : ℝ) ^ 2) • (Δpoly n * Ppoly n σ)
  calc S1 + (S2 + T_split) + (S3 + T_merge)
      = (T_merge + T_split) + (S1 + S2 + S3) := by abel
    _ = (T_merge + T_split) +
          ((2 * (n : ℝ) - 1) * (n : ℝ) + ∑ i : Fin n, (i.1 : ℝ) ^ 2) • (Δpoly n * Ppoly n σ) := by
        rw [hcomb]

/-! ### Part 4: Eigenvalue formula, Parseval, and spectral interval `[0, 2]` -/

def eigNum (n : ℕ) (a : Shape n n) : ℝ :=
  (∑ i : Fin n, (mExp a i : ℝ) ^ 2) - (∑ i : Fin n, (i.1 : ℝ) ^ 2) - (2 * (n : ℝ) - 1) * (n : ℝ)

def eigVal (n : ℕ) (a : Shape n n) : ℝ :=
  eigNum n a / ((n : ℝ) * ((n : ℝ) - 1))

lemma Kperm_schurChar {n : ℕ} (hn : 2 ≤ n) (a : Shape n n) :
    Kperm n (schurChar n n a) = eigVal n a • schurChar n n a := by
  funext σ
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (toFinsupp (mExp a)))
    (E_op_Δpoly_mul_Ppoly n σ)
  have hadd : ∀ u v : MvPolynomial (Fin n) ℝ,
      (u + v).coeff (toFinsupp (mExp a)) = u.coeff (toFinsupp (mExp a)) + v.coeff (toFinsupp (mExp a)) :=
    fun u v => (MvPolynomial.lcoeff ℝ (toFinsupp (mExp a))).map_add u v
  rw [coeff_E_op, hadd, MvPolynomial.coeff_smul, smul_eq_mul,
    Finset.mul_sum, MvPolynomial.coeff_sum] at h
  change (∑ i : Fin n, (mExp a i : ℝ) ^ 2) * schurChar n n a σ =
    (∑ p ∈ offDiagPairs n, schurChar n n a (σ * Equiv.swap p.1 p.2)) +
    ((2 * (n : ℝ) - 1) * (n : ℝ) + ∑ i : Fin n, (i.1 : ℝ) ^ 2) * schurChar n n a σ at h
  have hsum_eq : ∑ p ∈ offDiagPairs n, schurChar n n a (σ * Equiv.swap p.1 p.2) =
      eigNum n a * schurChar n n a σ := by
    unfold eigNum; linarith
  change Kperm n (schurChar n n a) σ = eigVal n a * schurChar n n a σ
  unfold Kperm eigVal
  rw [hsum_eq]
  field_simp [hden]

lemma abs_eigVal_le_one {n : ℕ} (hn : 2 ≤ n) (a : Shape n n) : |eigVal n a| ≤ 1 := by
  have hne : (Finset.univ : Finset (G n)).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨σ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun σ : G n => |schurChar n n a σ|) hne
  have hpos : 0 < |schurChar n n a σ₀| := by
    by_contra hle
    have h0 : |schurChar n n a σ₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    have hall0 : ∀ σ : G n, schurChar n n a σ = 0 := fun σ =>
      abs_eq_zero.mp (le_antisymm ((hmax σ (Finset.mem_univ σ)).trans_eq h0) (abs_nonneg _))
    have h1 := schurChar_orthonormal n n a a
    simp only [↓reduceIte, ipPerm, hall0, mul_zero, Finset.sum_const_zero] at h1
    norm_num at h1
  have hbd := Kperm_abs_le_max hn (schurChar n n a) |schurChar n n a σ₀|
    (fun σ => hmax σ (Finset.mem_univ σ)) σ₀
  rw [Kperm_schurChar hn a, Pi.smul_apply, smul_eq_mul, abs_mul] at hbd
  exact le_of_mul_le_mul_right (by simpa using hbd) hpos

lemma one_sub_eigVal_mem_Icc {n : ℕ} (hn : 2 ≤ n) (a : Shape n n) :
    1 - eigVal n a ∈ Set.Icc (0 : ℝ) 2 := by
  have h := abs_le.mp (abs_eigVal_le_one hn a)
  exact ⟨by linarith, by linarith⟩

lemma Kperm_iterate_schurChar {n : ℕ} (hn : 2 ≤ n) (a : Shape n n) (m : ℕ) :
    (Kperm n)^[m] (schurChar n n a) = (eigVal n a) ^ m • schurChar n n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Kperm_smul, Kperm_schurChar hn a, smul_smul, pow_succ]

lemma Kperm_iterate_linear {n : ℕ} (m : ℕ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → G n → ℝ) :
    (Kperm n)^[m] (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • ((Kperm n)^[m] (f i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Kperm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Kperm_smul, Function.iterate_succ_apply']

lemma ipPerm_Kperm_iterate_spectral {n : ℕ} (hn : 2 ≤ n) (f : G n → ℝ)
    (hf : ∀ σ τ : G n, f (τ * σ * τ⁻¹) = f σ) (m : ℕ) :
    ipPerm n f ((Kperm n)^[m] f) =
      ∑ a : Shape n n, (ipPerm n f (schurChar n n a)) ^ 2 * (eigVal n a) ^ m := by
  have hf_exp := schurChar_complete n f hf
  let c : Shape n n → ℝ := fun a => ipPerm n f (schurChar n n a)
  have hf_exp' : f = ∑ a : Shape n n, c a • schurChar n n a := hf_exp
  conv_lhs => rw [hf_exp']
  rw [Kperm_iterate_linear]
  simp_rw [Kperm_iterate_schurChar hn, smul_smul]
  change (1 / (n.factorial : ℝ)) *
    ∑ σ : G n, (∑ a : Shape n n, c a • schurChar n n a) σ *
      (∑ b : Shape n n, (c b * eigVal n b ^ m) • schurChar n n b) σ =
    ∑ a : Shape n n, c a ^ 2 * eigVal n a ^ m
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ b : Shape n n,
      ∑ σ : G n,
        (1 / (n.factorial : ℝ)) *
          (c a * schurChar n n a σ * (c b * eigVal n b ^ m * schurChar n n b σ)) =
      c a * c b * eigVal n b ^ m * ipPerm n (schurChar n n a) (schurChar n n b) := by
    intro b
    conv_rhs => rw [ipPerm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hterm, schurChar_orthonormal]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, mul_one]; ring
  · intro b _ hba; simp [hba.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma ipPerm_Kperm_iterate_centered {n : ℕ} (hn : 2 ≤ n) (f : G n → ℝ)
    (hf : ∀ σ τ : G n, f (τ * σ * τ⁻¹) = f σ)
    (hmean : ipPerm n f (fun _ => 1) = 0) (m : ℕ) :
    ipPerm n f ((Kperm n)^[m] f) =
      ∑ a ∈ Finset.univ.erase (trivShape n (by omega)),
        (ipPerm n f (schurChar n n a)) ^ 2 * (eigVal n a) ^ m := by
  rw [ipPerm_Kperm_iterate_spectral hn f hf m]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (trivShape n (by omega)))]
  have htriv : ipPerm n f (schurChar n n (trivShape n (by omega))) = 0 := by
    have heq : schurChar n n (trivShape n (by omega)) = fun _ => 1 :=
      funext (schurChar_triv n (by omega))
    rw [heq, hmean]
  rw [htriv]
  ring

end TothP1C
