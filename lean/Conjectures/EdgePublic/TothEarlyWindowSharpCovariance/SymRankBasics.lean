import Mathlib

/-!
# Finite Symmetric-Group Rank Basics, Exact Cycle Counting, Sorting Contractions, and H_m

Self-contained finitary foundation on `Equiv.Perm (Fin k)` for split-merge mixing.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Finset BigOperators

/-! ## Section 1: Exact Public Interface Definitions -/

def bl (f : (ℕ → ℝ) → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y (a : ℝ), (∀ i, |x i - y i| ≤ a) → |f x - f y| ≤ a

def lenK (k : ℕ) (π : Equiv.Perm (Fin k)) (x : Fin k) : ℕ :=
  ((List.range (k + 1)).filter
    (fun j => decide (0 < j ∧ Nat.iterate (π : Fin k → Fin k) j x = x))).headD 0

noncomputable def aboveK (k : ℕ) (π : Equiv.Perm (Fin k)) (j : ℕ) : ℝ :=
  ∑ x : Fin k, if j ≤ lenK k π x then (1 : ℝ) / (lenK k π x : ℝ) else 0

noncomputable def ranksK (k : ℕ) (π : Equiv.Perm (Fin k)) (i : ℕ) : ℝ :=
  ((((Finset.range (k + 1)).filter (fun j => (i : ℝ) < aboveK k π j)).sup id : ℕ) : ℝ) / (k : ℝ)

noncomputable def unifK (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) : ℝ :=
  (1 / (k.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin k), f π

noncomputable def K_op (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) (π : Equiv.Perm (Fin k)) : ℝ :=
  (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k, f (π * Equiv.swap a b)

noncomputable def P_t (k : ℕ) (s : ℝ) (f : Equiv.Perm (Fin k) → ℝ) (π : Equiv.Perm (Fin k)) : ℝ :=
  Real.exp (-s) * ∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] f π)

noncomputable def covK (k : ℕ) (s η : ℝ) (g : (ℕ → ℝ) → ℝ) : ℝ :=
  unifK k (fun π => g (fun i => η * ranksK k π i) *
      P_t k s (fun τ => g (fun i => η * ranksK k τ i)) π) -
  unifK k (fun π => g (fun i => η * ranksK k π i)) *
  unifK k (fun π => g (fun i => η * ranksK k π i))

open Equiv

/-! ## Section 2: Cycle Lengths, Orbits, and Ranks -/

private lemma exists_pos_iterate_eq (k : ℕ) (π : Perm (Fin k)) (x : Fin k) :
    ∃ j, 0 < j ∧ j ≤ k ∧ (π : Fin k → Fin k)^[j] x = x := by
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 1) => (π : Fin k → Fin k)^[i.val] x) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · refine ⟨b.val - a.val, Nat.sub_pos_of_lt h, by omega, ?_⟩
    apply π.injective.iterate a.val
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact heq.symm
  · refine ⟨a.val - b.val, Nat.sub_pos_of_lt h, by omega, ?_⟩
    apply π.injective.iterate b.val
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact heq

private lemma lenK_spec (k : ℕ) (π : Perm (Fin k)) (x : Fin k) :
    0 < lenK k π x ∧ lenK k π x ≤ k ∧
    (π : Fin k → Fin k)^[lenK k π x] x = x ∧
    ∀ j, 0 < j → (π : Fin k → Fin k)^[j] x = x → lenK k π x ≤ j := by
  set L := (List.range (k + 1)).filter
    (fun j => decide (0 < j ∧ (π : Fin k → Fin k)^[j] x = x)) with hL_def
  have hne : L ≠ [] := by
    obtain ⟨j, hj0, hjk, hper⟩ := exists_pos_iterate_eq k π x
    intro hnil
    have hm : j ∈ L := by
      simp only [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hj0, hper⟩
    rw [hnil] at hm; exact List.not_mem_nil hm
  have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  cases hL : L with
  | nil => exact absurd hL hne
  | cons a tl =>
    have hhead : lenK k π x = a := by unfold lenK; rw [← hL_def, hL]; rfl
    rw [hhead]
    have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    simp only [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha_mem
    refine ⟨ha_mem.2.1, by omega, ha_mem.2.2, ?_⟩
    intro j hj0 hper
    by_cases hjk : j ≤ k
    · have hj_mem : j ∈ a :: tl := by
        rw [← hL, hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, hj0, hper⟩
      rcases List.mem_cons.mp hj_mem with rfl | htl
      · exact le_rfl
      · rw [hL] at hpw; exact le_of_lt ((List.pairwise_cons.mp hpw).1 j htl)
    · omega

lemma lenK_pos (k : ℕ) (π : Perm (Fin k)) (x : Fin k) : 0 < lenK k π x := (lenK_spec k π x).1
lemma lenK_le (k : ℕ) (π : Perm (Fin k)) (x : Fin k) : lenK k π x ≤ k := (lenK_spec k π x).2.1
lemma iterate_lenK (k : ℕ) (π : Perm (Fin k)) (x : Fin k) :
    (π : Fin k → Fin k)^[lenK k π x] x = x := (lenK_spec k π x).2.2.1
lemma lenK_minimal (k : ℕ) (π : Perm (Fin k)) (x : Fin k) {j : ℕ}
    (hj : 0 < j) (h : (π : Fin k → Fin k)^[j] x = x) : lenK k π x ≤ j :=
  (lenK_spec k π x).2.2.2 j hj h

lemma lenK_eq_of_period {k : ℕ} {π : Perm (Fin k)} {x : Fin k} {ℓ : ℕ}
    (hpos : 0 < ℓ) (hper : (π : Fin k → Fin k)^[ℓ] x = x)
    (hmin : ∀ j, 0 < j → j < ℓ → (π : Fin k → Fin k)^[j] x ≠ x) :
    lenK k π x = ℓ := by
  have hle : lenK k π x ≤ ℓ := lenK_minimal k π x hpos hper
  by_contra hne
  exact hmin (lenK k π x) (lenK_pos k π x) (lt_of_le_of_ne hle hne) (iterate_lenK k π x)

lemma iterate_perm_conj {α : Type*} (σ π : Perm α) (n : ℕ) (x : α) :
    ((σ * π * σ⁻¹ : Perm α) : α → α)^[n] (σ x) = σ ((π : α → α)^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change σ (π (σ⁻¹ (σ ((π : α → α)^[n] x)))) = _
    rw [Perm.inv_def, Equiv.symm_apply_apply]

lemma lenK_conj (k : ℕ) (σ π : Perm (Fin k)) (x : Fin k) :
    lenK k (σ * π * σ⁻¹) (σ x) = lenK k π x := by
  apply lenK_eq_of_period (lenK_pos k π x)
  · rw [iterate_perm_conj, iterate_lenK]
  · intro j hj0 hjlt heq
    rw [iterate_perm_conj] at heq
    have := lenK_minimal k π x hj0 (σ.injective heq); omega

lemma lenK_apply_self (k : ℕ) (π : Perm (Fin k)) (x : Fin k) :
    lenK k π (π x) = lenK k π x := by simpa using lenK_conj k π π x

lemma lenK_iterate (k : ℕ) (π : Perm (Fin k)) (n : ℕ) (x : Fin k) :
    lenK k π ((π : Fin k → Fin k)^[n] x) = lenK k π x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', lenK_apply_self, ih]

lemma iterate_eq_self_of_dvd {α : Type*} (f : α → α) {x : α} {ℓ : ℕ}
    (h : f^[ℓ] x = x) {m : ℕ} (hdvd : ℓ ∣ m) : f^[m] x = x := by
  rcases hdvd with ⟨q, rfl⟩
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, h]

lemma sameCycle_iff_exists_nat_iterate {k : ℕ} {π : Perm (Fin k)} {x y : Fin k} :
    π.SameCycle x y ↔ ∃ n : ℕ, (π : Fin k → Fin k)^[n] x = y := by
  constructor
  · rintro ⟨z, rfl⟩
    set ℓ := lenK k π x
    have hℓ : (0 : ℤ) < ℓ := Int.natCast_pos.mpr (lenK_pos k π x)
    set r : ℤ := z % ℓ
    have hr0 : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hℓ)
    refine ⟨r.toNat, ?_⟩
    have hz : (ℓ : ℤ) * (z / ℓ) + r = z := Int.mul_ediv_add_emod z ℓ
    have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hper_z : (π ^ (ℓ : ℤ)) x = x := by
      rw [zpow_natCast, Perm.coe_pow]; exact iterate_lenK k π x
    have hmul_z : ∀ q : ℤ, (π ^ ((ℓ : ℤ) * q)) x = x := by
      intro q; rw [zpow_mul]
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add, zpow_one, Perm.coe_mul, Function.comp_apply, hper_z, ih]
      | pred n ih =>
        rw [zpow_sub, zpow_one, Perm.coe_mul, Function.comp_apply]
        have hinv : ((π ^ (ℓ : ℤ))⁻¹) x = x := by
          rw [Perm.inv_def, Equiv.symm_apply_eq]; exact hper_z.symm
        rw [hinv, ih]
    rw [← Perm.coe_pow, ← zpow_natCast, hr_cast]
    calc (π ^ r) x = (π ^ r) ((π ^ ((ℓ : ℤ) * (z / ℓ))) x) := by rw [hmul_z]
      _ = (π ^ (r + (ℓ : ℤ) * (z / ℓ))) x := by rw [zpow_add, Perm.coe_mul]; rfl
      _ = (π ^ z) x := by rw [add_comm, hz]
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩

lemma sameCycle_iff_exists_lt_lenK {k : ℕ} {π : Perm (Fin k)} {x y : Fin k} :
    π.SameCycle x y ↔ ∃ r < lenK k π x, (π : Fin k → Fin k)^[r] x = y := by
  rw [sameCycle_iff_exists_nat_iterate]
  constructor
  · rintro ⟨n, rfl⟩
    set ℓ := lenK k π x
    refine ⟨n % ℓ, Nat.mod_lt n (lenK_pos k π x), ?_⟩
    have hn : n = n % ℓ + ℓ * (n / ℓ) := by rw [add_comm]; exact (Nat.div_add_mod n ℓ).symm
    conv_rhs => rw [hn]
    rw [Function.iterate_add_apply, iterate_eq_self_of_dvd _ (iterate_lenK k π x) (dvd_mul_right ℓ _)]
  · rintro ⟨r, _, h⟩; exact ⟨r, h⟩

lemma lenK_eq_of_sameCycle {k : ℕ} {π : Perm (Fin k)} {x y : Fin k}
    (h : π.SameCycle x y) : lenK k π y = lenK k π x := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_iterate.mp h
  exact lenK_iterate k π n x

def orbitOf {k : ℕ} (π : Perm (Fin k)) (x : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun y => π.SameCycle x y)

def cyclesOf {k : ℕ} (π : Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (orbitOf π)

lemma mem_orbitOf {k : ℕ} {π : Perm (Fin k)} {x y : Fin k} :
    y ∈ orbitOf π x ↔ π.SameCycle x y := by simp [orbitOf]

lemma self_mem_orbitOf {k : ℕ} (π : Perm (Fin k)) (x : Fin k) :
    x ∈ orbitOf π x := mem_orbitOf.mpr (Perm.SameCycle.refl π x)

lemma orbitOf_eq_of_sameCycle {k : ℕ} {π : Perm (Fin k)} {x y : Fin k}
    (h : π.SameCycle x y) : orbitOf π y = orbitOf π x := by
  ext z; simp only [mem_orbitOf]; exact ⟨fun hyz => h.trans hyz, fun hxz => h.symm.trans hxz⟩

lemma orbitOf_eq_iff {k : ℕ} {π : Perm (Fin k)} {x y : Fin k} :
    orbitOf π x = orbitOf π y ↔ π.SameCycle x y := by
  constructor
  · intro heq; exact mem_orbitOf.mp (heq ▸ self_mem_orbitOf π y)
  · intro h; exact (orbitOf_eq_of_sameCycle h).symm

lemma orbitOf_disjoint_of_ne {k : ℕ} {π : Perm (Fin k)} {C₁ C₂ : Finset (Fin k)}
    (h1 : C₁ ∈ cyclesOf π) (h2 : C₂ ∈ cyclesOf π) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rcases mem_image.mp h1 with ⟨x, _, rfl⟩
  rcases mem_image.mp h2 with ⟨y, _, rfl⟩
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact hne (orbitOf_eq_iff.mpr ((mem_orbitOf.mp hzx).trans (mem_orbitOf.mp hzy).symm))

lemma card_orbitOf {k : ℕ} (π : Perm (Fin k)) (x : Fin k) :
    (orbitOf π x).card = lenK k π x := by
  have heq : orbitOf π x = (Finset.range (lenK k π x)).image (fun r => (π : Fin k → Fin k)^[r] x) := by
    ext y; simp only [mem_orbitOf, sameCycle_iff_exists_lt_lenK, mem_image, Finset.mem_range]
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hper : (π : Fin k → Fin k)^[b - a] x = x := by
      apply π.injective.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab.symm
    have := lenK_minimal k π x (Nat.sub_pos_of_lt h) hper; omega
  · have hper : (π : Fin k → Fin k)^[a - b] x = x := by
      apply π.injective.iterate b
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt h)]; exact hab
    have := lenK_minimal k π x (Nat.sub_pos_of_lt h) hper; omega

lemma card_cycle_eq_lenK {k : ℕ} {π : Perm (Fin k)} {C : Finset (Fin k)}
    (hC : C ∈ cyclesOf π) {x : Fin k} (hx : x ∈ C) : C.card = lenK k π x := by
  rcases mem_image.mp hC with ⟨y, _, rfl⟩
  rw [card_orbitOf, lenK_eq_of_sameCycle (mem_orbitOf.mp hx)]

lemma cyclesOf_biUnion {k : ℕ} (π : Perm (Fin k)) :
    (cyclesOf π).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, mem_univ, iff_true]
  exact ⟨orbitOf π x, mem_image_of_mem _ (mem_univ x), self_mem_orbitOf π x⟩

lemma sum_cyclesOf_biUnion {k : ℕ} (π : Perm (Fin k)) (g : Fin k → ℝ) :
    ∑ C ∈ cyclesOf π, ∑ x ∈ C, g x = ∑ x : Fin k, g x := by
  rw [← Finset.sum_biUnion (fun C₁ h1 C₂ h2 hne => orbitOf_disjoint_of_ne h1 h2 hne)]
  congr 1; exact cyclesOf_biUnion π

lemma sum_cyclesOf_eq_sum_univ {k : ℕ} (π : Perm (Fin k)) (F : ℕ → ℝ) :
    ∑ C ∈ cyclesOf π, F C.card = ∑ x : Fin k, F (lenK k π x) / (lenK k π x : ℝ) := by
  rw [← sum_cyclesOf_biUnion π]
  refine sum_congr rfl fun C hC => ?_
  rcases mem_image.mp hC with ⟨y, _, rfl⟩
  have hpos : (0 : ℝ) < ((orbitOf π y).card : ℝ) := by
    rw [card_orbitOf]; exact Nat.cast_pos.mpr (lenK_pos k π y)
  have hconst : ∑ x ∈ orbitOf π y, F (lenK k π x) / (lenK k π x : ℝ) =
      ∑ _x ∈ orbitOf π y, F (orbitOf π y).card / ((orbitOf π y).card : ℝ) :=
    sum_congr rfl fun x hx => by rw [card_cycle_eq_lenK hC hx]
  rw [hconst, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hpos)]

lemma aboveK_eq_card_cyclesOf (k : ℕ) (π : Perm (Fin k)) (j : ℕ) :
    aboveK k π j = (((cyclesOf π).filter (fun C => j ≤ C.card)).card : ℝ) := by
  have h := sum_cyclesOf_eq_sum_univ π (fun ℓ => if j ≤ ℓ then (1 : ℝ) else 0)
  simp only [Finset.sum_boole] at h
  rw [h]
  unfold aboveK
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma aboveK_conj (k : ℕ) (σ π : Perm (Fin k)) (j : ℕ) :
    aboveK k (σ * π * σ⁻¹) j = aboveK k π j := by
  unfold aboveK
  refine (Fintype.sum_equiv σ _ _ fun x => ?_).symm
  rw [lenK_conj]

lemma ranksK_conj_inv (k : ℕ) (σ π : Perm (Fin k)) (i : ℕ) :
    ranksK k (σ * π * σ⁻¹) i = ranksK k π i := by
  unfold ranksK; simp_rw [aboveK_conj]

lemma ranksK_nonneg (k : ℕ) (π : Perm (Fin k)) (i : ℕ) : 0 ≤ ranksK k π i := by
  unfold ranksK; positivity

lemma ranksK_le_one (k : ℕ) (π : Perm (Fin k)) (i : ℕ) : ranksK k π i ≤ 1 := by
  unfold ranksK
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hk)]
    norm_cast
    exact Finset.sup_le fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hj).1)

lemma ranksK_antitone (k : ℕ) (π : Perm (Fin k)) : Antitone (ranksK k π) := by
  intro i₁ i₂ hle; unfold ranksK
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  norm_cast
  exact Finset.sup_mono fun j hj => by
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt (Nat.cast_le.mpr hle) hj.2⟩

/-! ## Section 3: Uniform Average, Swap Kernel K_op, Semigroup P_t -/

lemma unifK_const (k : ℕ) (c : ℝ) : unifK k (fun _ => c) = c := by
  unfold unifK
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hpos]

lemma unifK_add (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π + g π) = unifK k f + unifK k g := by
  unfold unifK; rw [sum_add_distrib, mul_add]

lemma unifK_sub (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π - g π) = unifK k f - unifK k g := by
  unfold unifK; rw [sum_sub_distrib, mul_sub]

lemma unifK_smul (k : ℕ) (c : ℝ) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => c * f π) = c * unifK k f := by
  unfold unifK; rw [← mul_sum]; ring

lemma unifK_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → Perm (Fin k) → ℝ) :
    unifK k (fun π => ∑ a ∈ s, f a π) = ∑ a ∈ s, unifK k (f a) := by
  unfold unifK; rw [sum_comm, mul_sum]

lemma unifK_mono {k : ℕ} {f g : Perm (Fin k) → ℝ} (h : ∀ π, f π ≤ g π) :
    unifK k f ≤ unifK k g := by
  unfold unifK
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => h π) (by positivity)

lemma unifK_nonneg {k : ℕ} {f : Perm (Fin k) → ℝ} (h : ∀ π, 0 ≤ f π) :
    0 ≤ unifK k f := by
  unfold unifK; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => h π)

lemma unifK_mul_right (k : ℕ) (σ : Perm (Fin k)) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f (π * σ)) = unifK k f := by
  unfold unifK; congr 1; exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl

lemma unifK_mul_left (k : ℕ) (σ : Perm (Fin k)) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f (σ * π)) = unifK k f := by
  unfold unifK; congr 1; exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

lemma unifK_conj (k : ℕ) (σ : Perm (Fin k)) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f (σ * π * σ⁻¹)) = unifK k f := by
  calc unifK k (fun π => f (σ * π * σ⁻¹)) = unifK k (fun π => f (σ * (π * σ⁻¹))) := by
        simp_rw [mul_assoc]
    _ = unifK k (fun π => f (σ * π)) := unifK_mul_right k σ⁻¹ (fun π => f (σ * π))
    _ = unifK k f := unifK_mul_left k σ f

lemma unifK_K_op {k : ℕ} (hk : 1 ≤ k) (f : Perm (Fin k) → ℝ) :
    unifK k (K_op k f) = unifK k f := by
  unfold K_op
  rw [unifK_smul, unifK_sum]
  simp_rw [unifK_sum, unifK_mul_right]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

lemma K_op_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) : K_op k (fun _ => c) = fun _ => c := by
  ext π; unfold K_op
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk0]

lemma K_op_add (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    K_op k (fun π => f π + g π) = fun π => K_op k f π + K_op k g π := by
  ext π; unfold K_op; simp only [sum_add_distrib, mul_add]

lemma K_op_sub (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    K_op k (fun π => f π - g π) = fun π => K_op k f π - K_op k g π := by
  ext π; unfold K_op; simp only [sum_sub_distrib, mul_sub]

lemma K_op_smul (k : ℕ) (c : ℝ) (f : Perm (Fin k) → ℝ) :
    K_op k (fun π => c * f π) = fun π => c * K_op k f π := by
  ext π; unfold K_op; simp only [← mul_sum]; ring

lemma K_op_self_adjoint (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * K_op k g π) = unifK k (fun π => K_op k f π * g π) := by
  have hL : (fun π => f π * K_op k g π) = fun π => (1 / ((k : ℝ) ^ 2)) *
      ∑ a : Fin k, ∑ b : Fin k, f π * g (π * swap a b) := by
    ext π; unfold K_op; simp_rw [mul_left_comm (f π), mul_sum]
  have hR : (fun π => K_op k f π * g π) = fun π => (1 / ((k : ℝ) ^ 2)) *
      ∑ a : Fin k, ∑ b : Fin k, f (π * swap a b) * g π := by
    ext π; unfold K_op; simp_rw [mul_assoc, Finset.sum_mul]
  rw [hL, hR, unifK_smul, unifK_smul, unifK_sum, unifK_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [unifK_sum, unifK_sum]
  refine sum_congr rfl fun b _ => ?_
  have h := unifK_mul_right k (swap a b) (fun π => f π * g (π * swap a b))
  simpa [mul_assoc] using h.symm

lemma K_op_iter_eq_swap_avg {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    (f : Perm (Fin k) → ℝ) (π : Perm (Fin k)) :
    ((K_op k)^[m] f π) =
      (1 / ((k : ℝ) ^ (2 * m))) *
        ∑ e : Fin m → Fin k × Fin k,
          f (π * ((List.finRange m).map (fun i => swap (e i).1 (e i).2)).prod) := by
  induction m generalizing π with
  | zero =>
    rw [Fintype.sum_unique]
    change f π = (1 / ((k : ℝ) ^ 0)) * f (π * 1)
    rw [pow_zero, div_one, one_mul, mul_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k, ((K_op k)^[m] f (π * swap a b)) = _
    have hih : ∑ a : Fin k, ∑ b : Fin k, ((K_op k)^[m] f (π * swap a b)) =
        ∑ a : Fin k, ∑ b : Fin k, (1 / ((k : ℝ) ^ (2 * m))) *
          ∑ e' : Fin m → Fin k × Fin k,
            f ((π * swap a b) *
              ((List.finRange m).map (fun i => swap (e' i).1 (e' i).2)).prod) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ih (π * swap a b)
    rw [hih]
    have hpull :
        (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k,
          (1 / ((k : ℝ) ^ (2 * m))) *
            ∑ e' : Fin m → Fin k × Fin k,
              f ((π * swap a b) *
                ((List.finRange m).map (fun i => swap (e' i).1 (e' i).2)).prod) =
        (1 / ((k : ℝ) ^ (2 * (m + 1)))) *
          ∑ p : (Fin k × Fin k) × (Fin m → Fin k × Fin k),
            f (π * (swap p.1.1 p.1.2 *
              ((List.finRange m).map (fun i => swap (p.2 i).1 (p.2 i).2)).prod)) := by
      simp_rw [← mul_sum, Fintype.sum_prod_type, mul_assoc]
      have hpow : (1 / ((k : ℝ) ^ 2)) * (1 / ((k : ℝ) ^ (2 * m))) =
          1 / ((k : ℝ) ^ (2 * (m + 1))) := by
        rw [one_div_mul_one_div, ← pow_add, show 2 + 2 * m = 2 * (m + 1) by omega]
      rw [← mul_assoc, hpow]
    rw [hpull]
    congr 1
    let eqv : (Fin (m + 1) → Fin k × Fin k) ≃ (Fin k × Fin k) × (Fin m → Fin k × Fin k) :=
      (Fin.consEquiv (fun _ => Fin k × Fin k)).symm
    refine (Fintype.sum_equiv eqv _ _ fun e => ?_).symm
    have hlist :
        ((List.finRange (m + 1)).map (fun i => swap (e i).1 (e i).2)).prod =
        swap (e 0).1 (e 0).2 *
          ((List.finRange m).map (fun i => swap (e i.succ).1 (e i.succ).2)).prod := by
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]; rfl
    rw [hlist]; rfl

lemma K_op_abs_le (k : ℕ) (f : Perm (Fin k) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ π, |f π| ≤ M) (π : Perm (Fin k)) : |K_op k f π| ≤ M := by
  unfold K_op
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hM]
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / ((k : ℝ) ^ 2)) * |∑ a : Fin k, ∑ b : Fin k, f (π * swap a b)|
        ≤ (1 / ((k : ℝ) ^ 2)) * ∑ a : Fin k, ∑ b : Fin k, |f (π * swap a b)| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (1 / ((k : ℝ) ^ 2)) * ∑ _a : Fin k, ∑ _b : Fin k, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hf _)
            (by positivity)
      _ = M := by
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk0]

lemma K_op_iter_abs_le (k : ℕ) (f : Perm (Fin k) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ π, |f π| ≤ M) (m : ℕ) (π : Perm (Fin k)) : |((K_op k)^[m] f π)| ≤ M := by
  induction m generalizing π with
  | zero => exact hf π
  | succ m ih => rw [Function.iterate_succ_apply']; exact K_op_abs_le k _ hM ih π

lemma P_t_summable (k : ℕ) (s : ℝ) (f : Perm (Fin k) → ℝ) (π : Perm (Fin k)) :
    Summable (fun m : ℕ => (s ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] f π)) := by
  set M := ∑ τ : Perm (Fin k), |f τ|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : ∀ τ, |f τ| ≤ M := fun τ =>
    Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (mem_univ τ)
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |s|).mul_right M) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (show (0 : ℝ) ≤ (m.factorial : ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left (K_op_iter_abs_le k f hM hf m π) (by positivity)

lemma K_op_iter_unifK {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (f : Perm (Fin k) → ℝ) :
    unifK k ((K_op k)^[m] f) = unifK k f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', unifK_K_op hk, ih]

lemma K_op_iter_self_adjoint (k : ℕ) (m : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * (K_op k)^[m] g π) = unifK k (fun π => (K_op k)^[m] f π * g π) := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    calc unifK k (fun π => f π * (K_op k)^[m + 1] g π)
        = unifK k (fun π => f π * K_op k ((K_op k)^[m] g) π) := by simp_rw [Function.iterate_succ_apply']
      _ = unifK k (fun π => K_op k f π * (K_op k)^[m] g π) := K_op_self_adjoint k f _
      _ = unifK k (fun π => (K_op k)^[m] (K_op k f) π * g π) := ih (K_op k f) g
      _ = unifK k (fun π => (K_op k)^[m + 1] f π * g π) := by simp_rw [← Function.iterate_succ_apply]

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' m : ℕ, x ^ m / (m.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma unifK_P_t {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (f : Perm (Fin k) → ℝ) :
    unifK k (P_t k s f) = unifK k f := by
  have h1 : unifK k (P_t k s f) = Real.exp (-s) *
      ∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) * unifK k ((K_op k)^[m] f) := by
    unfold P_t unifK
    rw [← mul_sum, mul_left_comm]; congr 1
    rw [← Summable.tsum_finsetSum (fun π _ => P_t_summable k s f π), ← tsum_mul_left]
    congr 1; ext m; rw [← mul_sum]; ring
  rw [h1]
  simp_rw [K_op_iter_unifK hk, tsum_mul_right, tsum_pow_div_factorial_eq_exp]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma P_t_self_adjoint (k : ℕ) (s : ℝ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * P_t k s g π) = unifK k (fun π => P_t k s f π * g π) := by
  have hL : unifK k (fun π => f π * P_t k s g π) =
      Real.exp (-s) * ∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) *
        unifK k (fun π => f π * (K_op k)^[m] g π) := by
    unfold P_t unifK
    have hm : ∀ π, f π * (Real.exp (-s) * ∑' m, (s ^ m / (m.factorial : ℝ)) * (K_op k)^[m] g π) =
        Real.exp (-s) * ∑' m, f π * ((s ^ m / (m.factorial : ℝ)) * (K_op k)^[m] g π) :=
      fun π => by rw [mul_left_comm, ← tsum_mul_left]
    simp_rw [hm, ← mul_sum]; rw [mul_left_comm]; congr 1
    rw [← Summable.tsum_finsetSum (fun π _ => (P_t_summable k s g π).mul_left (f π)),
      ← tsum_mul_left]
    congr 1; ext m; simp_rw [mul_left_comm (f _), ← mul_sum]; ring
  have hR : unifK k (fun π => P_t k s f π * g π) =
      Real.exp (-s) * ∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) *
        unifK k (fun π => (K_op k)^[m] f π * g π) := by
    unfold P_t unifK
    have hm : ∀ π, (Real.exp (-s) * ∑' m, (s ^ m / (m.factorial : ℝ)) * (K_op k)^[m] f π) * g π =
        Real.exp (-s) * ∑' m, ((s ^ m / (m.factorial : ℝ)) * (K_op k)^[m] f π) * g π :=
      fun π => by rw [mul_assoc, ← tsum_mul_right]
    simp_rw [hm, ← mul_sum]; rw [mul_left_comm]; congr 1
    rw [← Summable.tsum_finsetSum (fun π _ => (P_t_summable k s f π).mul_right (g π)),
      ← tsum_mul_left]
    congr 1; ext m; simp_rw [mul_assoc, ← mul_sum]; ring
  rw [hL, hR]; congr 1; congr 1; ext m; rw [K_op_iter_self_adjoint]

lemma P_t_const {k : ℕ} (hk : 1 ≤ k) (s c : ℝ) : P_t k s (fun _ => c) = fun _ => c := by
  ext π; unfold P_t
  have hiter : ∀ m : ℕ, ((K_op k)^[m] (fun _ => c) π) = c := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, K_op_const hk]; exact ih
  simp_rw [hiter, tsum_mul_right, tsum_pow_div_factorial_eq_exp]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma P_t_sub (k : ℕ) (s : ℝ) (f g : Perm (Fin k) → ℝ) :
    P_t k s (fun π => f π - g π) = fun π => P_t k s f π - P_t k s g π := by
  ext π; unfold P_t
  have hiter : ∀ m, (K_op k)^[m] (fun τ => f τ - g τ) = fun τ => (K_op k)^[m] f τ - (K_op k)^[m] g τ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      ext τ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, K_op_sub]
  simp_rw [hiter, mul_sub]
  rw [(P_t_summable k s f π).tsum_sub (P_t_summable k s g π), mul_sub]

lemma covK_eq_inner_centered {k : ℕ} (hk : 1 ≤ k) (s η : ℝ) (g : (ℕ → ℝ) → ℝ) :
    let h : Perm (Fin k) → ℝ := fun π => g (fun i => η * ranksK k π i)
    let f : Perm (Fin k) → ℝ := fun π => h π - unifK k h
    covK k s η g = unifK k (fun π => f π * P_t k s f π) := by
  intro h f; unfold covK
  have hf_P : P_t k s f = fun π => P_t k s h π - unifK k h := by
    change P_t k s (fun π => h π - unifK k h) = _; rw [P_t_sub, P_t_const hk]
  have h1 : (fun π => f π * P_t k s f π) =
      fun π => h π * P_t k s h π - unifK k h * h π - unifK k h * P_t k s h π +
        (unifK k h * unifK k h) := by
    ext π; rw [hf_P]; dsimp [f]; ring
  rw [h1, unifK_add, unifK_sub, unifK_sub, unifK_smul, unifK_smul, unifK_P_t hk, unifK_const]; ring

lemma dirichlet_eq_half_sq_avg {k : ℕ} (hk : 1 ≤ k) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * (f π - K_op k f π)) =
      (1 / 2 : ℝ) * unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
        ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ π, (1 / ((k : ℝ) ^ 2)) *
      ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2 =
      (f π) ^ 2 + K_op k (fun τ => (f τ) ^ 2) π - 2 * (f π * K_op k f π) := by
    intro π
    have hsq : ∀ a b : Fin k, (f π - f (π * swap a b)) ^ 2 =
        (f π) ^ 2 + (f (π * swap a b)) ^ 2 - 2 * (f π * f (π * swap a b)) :=
      fun _ _ => by ring
    simp_rw [hsq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    unfold K_op
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk0]
  simp_rw [hexp]
  rw [unifK_sub, unifK_add, unifK_smul, unifK_K_op hk]
  have h2 : (fun π => f π * (f π - K_op k f π)) = fun π => (f π) ^ 2 - f π * K_op k f π := by
    ext π; ring
  rw [h2, unifK_sub]; ring

lemma dirichlet_nonneg (k : ℕ) (f : Perm (Fin k) → ℝ) :
    0 ≤ unifK k (fun π => f π * (f π - K_op k f π)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · apply unifK_nonneg; intro π
    have h0 : K_op 0 f π = 0 := by simp [K_op]
    rw [h0, sub_zero]; exact mul_self_nonneg _
  · rw [dirichlet_eq_half_sq_avg hk]
    exact mul_nonneg (by positivity) (unifK_nonneg fun _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ## Section 4: Spectral Decomposition of `I - K_op k` -/

noncomputable def K_mat (k : ℕ) : Matrix (Perm (Fin k)) (Perm (Fin k)) ℝ :=
  fun π τ => (1 / ((k : ℝ) ^ 2)) *
    (((Finset.univ : Finset (Fin k × Fin k)).filter
      (fun p => π * swap p.1 p.2 = τ)).card : ℝ)

noncomputable def L_mat (k : ℕ) : Matrix (Perm (Fin k)) (Perm (Fin k)) ℝ :=
  1 - K_mat k

lemma K_mat_mulVec (k : ℕ) (f : Perm (Fin k) → ℝ) : (K_mat k).mulVec f = K_op k f := by
  ext π
  simp only [Matrix.mulVec, dotProduct, K_mat, K_op, mul_assoc]
  rw [← mul_sum]; congr 1
  calc ∑ τ : Perm (Fin k),
        (((Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p => π * swap p.1 p.2 = τ)).card : ℝ) * f τ
      = ∑ τ : Perm (Fin k), ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p => π * swap p.1 p.2 = τ), f (π * swap p.1 p.2) := by
        refine sum_congr rfl fun τ _ => ?_
        have h : ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun p => π * swap p.1 p.2 = τ), f (π * swap p.1 p.2) =
            ∑ _p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun p => π * swap p.1 p.2 = τ), f τ :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        rw [h, sum_const, nsmul_eq_mul]
    _ = ∑ p : Fin k × Fin k, f (π * swap p.1 p.2) :=
        sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ = ∑ a : Fin k, ∑ b : Fin k, f (π * swap a b) := Fintype.sum_prod_type _

lemma L_mat_mulVec (k : ℕ) (f : Perm (Fin k) → ℝ) :
    (L_mat k).mulVec f = fun π => f π - K_op k f π := by
  ext π; simp [L_mat, Matrix.sub_mulVec, K_mat_mulVec]

lemma L_mat_isHermitian (k : ℕ) : (L_mat k).IsHermitian := by
  apply Matrix.isHermitian_one.sub
  ext π τ; simp only [Matrix.conjTranspose_apply, star_trivial, K_mat]
  congr 2; refine congrArg Finset.card ?_
  ext p; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => by rw [← h, mul_assoc, swap_mul_self, mul_one],
         fun h => by rw [← h, mul_assoc, swap_mul_self, mul_one]⟩

noncomputable def eigBasis (k : ℕ) :
    OrthonormalBasis (Perm (Fin k)) ℝ (EuclideanSpace ℝ (Perm (Fin k))) :=
  (L_mat_isHermitian k).eigenvectorBasis

noncomputable def eigVal (k : ℕ) : Perm (Fin k) → ℝ :=
  (L_mat_isHermitian k).eigenvalues

noncomputable def specCoeff (k : ℕ) (f : Perm (Fin k) → ℝ) (i : Perm (Fin k)) : ℝ :=
  (1 / Real.sqrt (k.factorial : ℝ)) * inner ℝ (eigBasis k i) (WithLp.toLp 2 f)

lemma K_op_eigBasis (k : ℕ) (i : Perm (Fin k)) :
    K_op k (eigBasis k i).ofLp = fun π => (1 - eigVal k i) * (eigBasis k i).ofLp π := by
  have hL := (L_mat_isHermitian k).mulVec_eigenvectorBasis i
  change (L_mat k).mulVec (eigBasis k i).ofLp = eigVal k i • (eigBasis k i).ofLp at hL
  rw [L_mat_mulVec] at hL
  ext π; have hπ := congrFun hL π; simp only [Pi.smul_apply, smul_eq_mul] at hπ; linarith

lemma K_op_iter_eigBasis (k : ℕ) (i : Perm (Fin k)) (m : ℕ) :
    (K_op k)^[m] (eigBasis k i).ofLp = fun π => (1 - eigVal k i) ^ m * (eigBasis k i).ofLp π := by
  induction m with
  | zero => ext π; simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, K_op_smul, K_op_eigBasis]; ext π; ring

lemma P_t_eigBasis (k : ℕ) (s : ℝ) (i : Perm (Fin k)) :
    P_t k s (eigBasis k i).ofLp = fun π => Real.exp (-s * eigVal k i) * (eigBasis k i).ofLp π := by
  ext π; unfold P_t
  simp_rw [K_op_iter_eigBasis]
  have ht : ∀ m : ℕ, (s ^ m / (m.factorial : ℝ)) * ((1 - eigVal k i) ^ m * (eigBasis k i).ofLp π) =
      ((s * (1 - eigVal k i)) ^ m / (m.factorial : ℝ)) * (eigBasis k i).ofLp π :=
    fun m => by rw [mul_pow]; ring
  simp_rw [ht, tsum_mul_right, tsum_pow_div_factorial_eq_exp]
  rw [← mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring

lemma inner_unifK_eq (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * g π) =
      (1 / (k.factorial : ℝ)) * inner ℝ (WithLp.toLp 2 f) (WithLp.toLp 2 g) := by
  unfold unifK; rw [EuclideanSpace.inner_eq_star_dotProduct]
  congr 1; simp only [dotProduct, star_trivial, mul_comm]

lemma unifK_inner_eq_sum_specCoeff (k : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * g π) =
      ∑ i : Perm (Fin k), specCoeff k f i * specCoeff k g i := by
  rw [inner_unifK_eq, ← (eigBasis k).sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g),
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold specCoeff
  have hsq : (1 / Real.sqrt (k.factorial : ℝ)) * (1 / Real.sqrt (k.factorial : ℝ)) =
      1 / (k.factorial : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [real_inner_comm (WithLp.toLp 2 f) (eigBasis k i), ← hsq]; ring

lemma unifK_sq_eq_sum_specCoeff_sq (k : ℕ) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => (f π) ^ 2) = ∑ i : Perm (Fin k), (specCoeff k f i) ^ 2 := by
  simp_rw [sq]; exact unifK_inner_eq_sum_specCoeff k f f

lemma specCoeff_K_op (k : ℕ) (f : Perm (Fin k) → ℝ) (i : Perm (Fin k)) :
    specCoeff k (K_op k f) i = (1 - eigVal k i) * specCoeff k f i := by
  have h := K_op_self_adjoint k (eigBasis k i).ofLp f
  rw [K_op_eigBasis] at h; simp_rw [inner_unifK_eq] at h
  have hpos : (1 / (k.factorial : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have h1 := mul_left_cancel₀ hpos h
  have h2 : WithLp.toLp 2 (fun π => (1 - eigVal k i) * (eigBasis k i).ofLp π) =
      (1 - eigVal k i) • eigBasis k i := by ext π; rfl
  rw [h2, real_inner_smul_left] at h1
  unfold specCoeff; rw [h1]; ring

lemma specCoeff_P_t (k : ℕ) (s : ℝ) (f : Perm (Fin k) → ℝ) (i : Perm (Fin k)) :
    specCoeff k (P_t k s f) i = Real.exp (-s * eigVal k i) * specCoeff k f i := by
  have h := P_t_self_adjoint k s (eigBasis k i).ofLp f
  rw [P_t_eigBasis] at h; simp_rw [inner_unifK_eq] at h
  have hpos : (1 / (k.factorial : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have h1 := mul_left_cancel₀ hpos h
  have h2 : WithLp.toLp 2 (fun π => Real.exp (-s * eigVal k i) * (eigBasis k i).ofLp π) =
      Real.exp (-s * eigVal k i) • eigBasis k i := by ext π; rfl
  rw [h2, real_inner_smul_left] at h1
  unfold specCoeff; rw [h1]; ring

lemma unifK_dirichlet_eq_sum_specCoeff_sq (k : ℕ) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * (f π - K_op k f π)) =
      ∑ i : Perm (Fin k), (specCoeff k f i) ^ 2 * eigVal k i := by
  have h1 : (fun π => f π * (f π - K_op k f π)) = fun π => f π * f π - f π * K_op k f π := by
    ext π; ring
  rw [h1, unifK_sub, unifK_inner_eq_sum_specCoeff, unifK_inner_eq_sum_specCoeff,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => by rw [specCoeff_K_op]; ring

lemma unifK_P_t_inner_eq_sum_specCoeff_sq (k : ℕ) (s : ℝ) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * P_t k s f π) =
      ∑ i : Perm (Fin k), (specCoeff k f i) ^ 2 * Real.exp (-s * eigVal k i) := by
  rw [unifK_inner_eq_sum_specCoeff]
  refine sum_congr rfl fun i _ => by rw [specCoeff_P_t]; ring

lemma eigVal_nonneg (k : ℕ) (i : Perm (Fin k)) : 0 ≤ eigVal k i := by
  have h := dirichlet_nonneg k (eigBasis k i).ofLp
  rw [unifK_dirichlet_eq_sum_specCoeff_sq] at h
  have hcoeff : ∀ j : Perm (Fin k),
      specCoeff k (eigBasis k i).ofLp j =
        if j = i then 1 / Real.sqrt (k.factorial : ℝ) else 0 := by
    intro j; unfold specCoeff
    change (1 / Real.sqrt (k.factorial : ℝ)) * inner ℝ (eigBasis k j) (eigBasis k i) = _
    rw [orthonormal_iff_ite.mp (eigBasis k).orthonormal j i]
    split_ifs <;> simp
  simp_rw [hcoeff] at h
  simp only [ite_pow, zero_pow (by norm_num : 2 ≠ 0), ite_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at h
  have hpos : 0 < (1 / Real.sqrt (k.factorial : ℝ)) ^ 2 := by
    have : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  exact nonneg_of_mul_nonneg_right h hpos

/-! ## Section 5: Exact `Sym(k)` Cycle Counting via `Perm.decomposeFin` -/

private lemma exists_perm_map_pair {k : ℕ} {a b c d : Fin k} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Perm (Fin k), σ a = c ∧ σ b = d := by
  let σ₁ : Perm (Fin k) := swap a c
  let σ₂ : Perm (Fin k) := swap (σ₁ b) d
  refine ⟨σ₂ * σ₁, ?_, by simp [σ₂]⟩
  simp only [σ₁, σ₂, Perm.coe_mul, Function.comp_apply, swap_apply_left]
  have hne : c ≠ swap a c b := fun heq =>
    hab ((swap a c).injective (heq.symm.trans (swap_apply_left a c).symm)).symm
  exact swap_apply_of_ne_of_ne hne hcd

private lemma sameCycle_conj_iff {k : ℕ} (σ π : Perm (Fin k)) (x y : Fin k) :
    (σ * π * σ⁻¹).SameCycle (σ x) (σ y) ↔ π.SameCycle x y := by
  simp only [sameCycle_iff_exists_nat_iterate]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, σ.injective (by rwa [iterate_perm_conj] at hr)⟩,
         fun ⟨r, hr⟩ => ⟨r, by rw [iterate_perm_conj, hr]⟩⟩

private lemma decomposeFin_symm_iterate_succ_of_not_sameCycle {n : ℕ}
    (e : Perm (Fin n)) (q x : Fin n) (hns : ¬ e.SameCycle q x) (r : ℕ) :
    ((Perm.decomposeFin.symm (q.succ, e) : Perm (Fin (n + 1))) :
      Fin (n + 1) → Fin (n + 1))^[r] x.succ = ((e : Fin n → Fin n)^[r] x).succ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Perm.decomposeFin_symm_apply_succ]
    have hne : e ((e : Fin n → Fin n)^[r] x) ≠ q := fun heq =>
      hns (sameCycle_iff_exists_nat_iterate.mpr
        ⟨r + 1, by rw [Function.iterate_succ_apply', heq]⟩).symm
    exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_injective _ |>.ne hne)

private lemma decomposeFin_symm_iterate_zero {n : ℕ} (e : Perm (Fin n)) (q : Fin n) :
    (∀ r : ℕ, 1 ≤ r → r ≤ lenK n e q →
      ((Perm.decomposeFin.symm (q.succ, e) : Perm (Fin (n + 1))) :
        Fin (n + 1) → Fin (n + 1))^[r] 0 = ((e : Fin n → Fin n)^[r - 1] q).succ) ∧
    ((Perm.decomposeFin.symm (q.succ, e) : Perm (Fin (n + 1))) :
      Fin (n + 1) → Fin (n + 1))^[lenK n e q + 1] 0 = 0 := by
  have hpart : ∀ r : ℕ, 1 ≤ r → r ≤ lenK n e q →
      ((Perm.decomposeFin.symm (q.succ, e) : Perm (Fin (n + 1))) :
        Fin (n + 1) → Fin (n + 1))^[r] 0 = ((e : Fin n → Fin n)^[r - 1] q).succ := by
    intro r hr1 hrle
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [Perm.decomposeFin_symm_apply_zero]
      · rw [Function.iterate_succ_apply', ih hrpos (by omega),
          Perm.decomposeFin_symm_apply_succ]
        have heq1 : e ((e : Fin n → Fin n)^[r - 1] q) = (e : Fin n → Fin n)^[r] q := by
          rw [← Function.iterate_succ_apply' (e : Fin n → Fin n)]
          congr 1; omega
        rw [heq1]
        have hne : (e : Fin n → Fin n)^[r] q ≠ q := fun heq => by
          have := lenK_minimal n e q hrpos heq; omega
        exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_injective _ |>.ne hne)
  refine ⟨hpart, ?_⟩
  rw [Function.iterate_succ_apply', hpart (lenK n e q) (lenK_pos n e q) le_rfl,
    Perm.decomposeFin_symm_apply_succ]
  have heq1 : e ((e : Fin n → Fin n)^[lenK n e q - 1] q) = q := by
    rw [← Function.iterate_succ_apply' (e : Fin n → Fin n),
      show (lenK n e q - 1).succ = lenK n e q by have := lenK_pos n e q; omega, iterate_lenK]
  rw [heq1, swap_apply_right]

private lemma decomposeFin_symm_lenK_zero {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    lenK (n + 1) (Perm.decomposeFin.symm (p, e)) 0 =
      Fin.cases 1 (fun q => lenK n e q + 1) p := by
  refine Fin.cases ?_ ?_ p
  · simp only [Fin.cases_zero]
    exact lenK_eq_of_period (by omega) (by simp [Perm.decomposeFin_symm_apply_zero])
      (fun j hj0 hj1 => by omega)
  · intro q; simp only [Fin.cases_succ]
    obtain ⟨hpart, hret⟩ := decomposeFin_symm_iterate_zero e q
    exact lenK_eq_of_period (by omega) hret fun j hj0 hjlt => by
      rw [hpart j hj0 (by omega)]; exact Fin.succ_ne_zero _

private lemma decomposeFin_symm_sameCycle_zero_succ {n : ℕ}
    (p : Fin (n + 1)) (e : Perm (Fin n)) (x : Fin n) :
    (Perm.decomposeFin.symm (p, e)).SameCycle 0 x.succ ↔
      ∃ q : Fin n, p = q.succ ∧ e.SameCycle q x := by
  refine Fin.cases ?_ ?_ p
  · constructor
    · intro hsc
      rw [sameCycle_iff_exists_lt_lenK, decomposeFin_symm_lenK_zero] at hsc
      simp only [Fin.cases_zero] at hsc
      rcases hsc with ⟨r, hr, heq⟩
      have hr0 : r = 0 := by omega
      subst hr0; simp only [Function.iterate_zero, id_eq] at heq
      exact absurd heq.symm (Fin.succ_ne_zero x)
    · rintro ⟨q, hq, _⟩; exact absurd hq.symm (Fin.succ_ne_zero q)
  · intro q
    obtain ⟨hpart, _⟩ := decomposeFin_symm_iterate_zero e q
    constructor
    · intro hsc
      rw [sameCycle_iff_exists_lt_lenK, decomposeFin_symm_lenK_zero] at hsc
      simp only [Fin.cases_succ] at hsc
      rcases hsc with ⟨r, hr, heq⟩
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp only [Function.iterate_zero, id_eq] at heq
        exact absurd heq.symm (Fin.succ_ne_zero x)
      · rw [hpart r hrpos (by omega)] at heq
        exact ⟨q, rfl, sameCycle_iff_exists_nat_iterate.mpr ⟨r - 1, Fin.succ_injective _ heq⟩⟩
    · rintro ⟨q', hqq', hsc⟩
      have hq : q = q' := Fin.succ_injective _ hqq'; subst hq
      obtain ⟨r, hrlt, heq⟩ := sameCycle_iff_exists_lt_lenK.mp hsc
      exact sameCycle_iff_exists_nat_iterate.mpr
        ⟨r + 1, by rw [hpart (r + 1) (by omega) (by omega)]; simp [heq]⟩

private lemma decomposeFin_symm_sameCycle_succ_succ {n : ℕ}
    (p : Fin (n + 1)) (e : Perm (Fin n)) (x y : Fin n) :
    (Perm.decomposeFin.symm (p, e)).SameCycle x.succ y.succ ↔ e.SameCycle x y := by
  refine Fin.cases ?_ ?_ p
  · have hiter : ∀ r : ℕ,
        ((Perm.decomposeFin.symm (0, e) : Perm (Fin (n + 1))) :
          Fin (n + 1) → Fin (n + 1))^[r] x.succ = ((e : Fin n → Fin n)^[r] x).succ := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply]
    simp only [sameCycle_iff_exists_nat_iterate, hiter, Fin.succ_inj]
  · intro q
    by_cases hxq : e.SameCycle q x
    · have h0x : (Perm.decomposeFin.symm (q.succ, e)).SameCycle 0 x.succ :=
        (decomposeFin_symm_sameCycle_zero_succ q.succ e x).mpr ⟨q, rfl, hxq⟩
      constructor
      · intro hxy
        obtain ⟨q', hqq', hqy⟩ := (decomposeFin_symm_sameCycle_zero_succ q.succ e y).mp (h0x.trans hxy)
        have hq : q = q' := Fin.succ_injective _ hqq'; subst hq
        exact hxq.symm.trans hqy
      · intro hxy
        exact h0x.symm.trans
          ((decomposeFin_symm_sameCycle_zero_succ q.succ e y).mpr ⟨q, rfl, hxq.trans hxy⟩)
    · have hiter := decomposeFin_symm_iterate_succ_of_not_sameCycle e q x hxq
      simp only [sameCycle_iff_exists_nat_iterate, hiter, Fin.succ_inj]

private lemma decomposeFin_symm_lenK_succ {n : ℕ}
    (p : Fin (n + 1)) (e : Perm (Fin n)) (x : Fin n) :
    lenK (n + 1) (Perm.decomposeFin.symm (p, e)) x.succ =
      if (∃ q : Fin n, p = q.succ ∧ e.SameCycle q x) then lenK n e x + 1 else lenK n e x := by
  refine Fin.cases ?_ ?_ p
  · have hno : ¬ ∃ q : Fin n, (0 : Fin (n + 1)) = q.succ ∧ e.SameCycle q x :=
      fun ⟨q, hq, _⟩ => Fin.succ_ne_zero q hq.symm
    simp only [hno, ↓reduceIte]
    have hiter : ∀ r : ℕ,
        ((Perm.decomposeFin.symm (0, e) : Perm (Fin (n + 1))) :
          Fin (n + 1) → Fin (n + 1))^[r] x.succ = ((e : Fin n → Fin n)^[r] x).succ := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply]
    exact lenK_eq_of_period (lenK_pos n e x) (by rw [hiter, iterate_lenK]) fun j hj0 hjlt heq => by
      rw [hiter] at heq; have := lenK_minimal n e x hj0 (Fin.succ_injective _ heq); omega
  · intro q
    have hiff : (∃ q' : Fin n, q.succ = q'.succ ∧ e.SameCycle q' x) ↔ e.SameCycle q x :=
      ⟨fun ⟨q', hq', hsc⟩ => by rwa [Fin.succ_injective _ hq'], fun hsc => ⟨q, rfl, hsc⟩⟩
    by_cases hqx : e.SameCycle q x
    · simp only [hiff, hqx, ↓reduceIte]
      have hsc : (Perm.decomposeFin.symm (q.succ, e)).SameCycle 0 x.succ :=
        (decomposeFin_symm_sameCycle_zero_succ q.succ e x).mpr ⟨q, rfl, hqx⟩
      rw [lenK_eq_of_sameCycle hsc, decomposeFin_symm_lenK_zero, Fin.cases_succ,
        lenK_eq_of_sameCycle hqx]
    · simp only [hiff, hqx, ↓reduceIte]
      have hiter := decomposeFin_symm_iterate_succ_of_not_sameCycle e q x hqx
      exact lenK_eq_of_period (lenK_pos n e x) (by rw [hiter, iterate_lenK]) fun j hj0 hjlt heq => by
        rw [hiter] at heq; have := lenK_minimal n e x hj0 (Fin.succ_injective _ heq); omega

private lemma unifK_succ_decomposeFin (n : ℕ) (f : Perm (Fin (n + 1)) → ℝ) :
    unifK (n + 1) f =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ p : Fin (n + 1), unifK n (fun e => f (Perm.decomposeFin.symm (p, e))) := by
  unfold unifK
  rw [← Fintype.sum_equiv Perm.decomposeFin.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul, one_div_mul_one_div]

lemma prob_lenK_eq (k : ℕ) (x : Fin k) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    unifK k (fun π => if lenK k π x = ℓ then (1 : ℝ) else 0) = 1 / (k : ℝ) := by
  induction k generalizing ℓ with
  | zero => omega
  | succ n ih =>
    have hsym : unifK (n + 1) (fun π => if lenK (n + 1) π x = ℓ then (1 : ℝ) else 0) =
        unifK (n + 1) (fun π => if lenK (n + 1) π 0 = ℓ then (1 : ℝ) else 0) := by
      symm; rw [← unifK_conj (n + 1) (swap x 0)]
      congr 1; ext π
      have hlen := lenK_conj (n + 1) (swap x 0) π x
      rw [swap_apply_left] at hlen; rw [hlen]
    rw [hsym, unifK_succ_decomposeFin, Fin.sum_univ_succ]
    have h0 : unifK n (fun e => if lenK (n + 1) (Perm.decomposeFin.symm (0, e)) 0 = ℓ
        then (1 : ℝ) else 0) = if 1 = ℓ then 1 else 0 := by
      simp only [decomposeFin_symm_lenK_zero, Fin.cases_zero, unifK_const]
    have hs : ∀ q : Fin n,
        unifK n (fun e => if lenK (n + 1) (Perm.decomposeFin.symm (q.succ, e)) 0 = ℓ
          then (1 : ℝ) else 0) = if 1 = ℓ then 0 else 1 / (n : ℝ) := by
      intro q
      simp only [decomposeFin_symm_lenK_zero, Fin.cases_succ]
      split_ifs with h1ℓ
      · subst h1ℓ
        have hfl : ∀ e : Perm (Fin n), lenK n e q ≠ 0 := fun e => ne_of_gt (lenK_pos n e q)
        simp [hfl, unifK]
      · have h2ℓ : 2 ≤ ℓ := by omega
        have heq : (fun e : Perm (Fin n) => if lenK n e q + 1 = ℓ then (1 : ℝ) else 0) =
            (fun e => if lenK n e q = ℓ - 1 then (1 : ℝ) else 0) := by
          ext e; congr 1; exact propext (by omega)
        rw [heq]; exact ih q (by omega) (by omega)
    rw [h0, sum_congr rfl fun q _ => hs q]
    split_ifs with h1ℓ
    · simp only [sum_const_zero, add_zero, mul_one]
    · simp only [zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : 0 < n := by omega
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]

lemma exp_count_cycles_of_len (k : ℕ) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    unifK k (fun π => (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ)) = 1 / (ℓ : ℝ) := by
  have hconv : ∀ π : Perm (Fin k),
      (((cyclesOf π).filter (fun C => C.card = ℓ)).card : ℝ) =
        ∑ x : Fin k, (1 / (ℓ : ℝ)) * (if lenK k π x = ℓ then (1 : ℝ) else 0) := by
    intro π
    have h := sum_cyclesOf_eq_sum_univ π (fun c => if c = ℓ then (1 : ℝ) else 0)
    simp only [Finset.sum_boole] at h
    rw [h]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with heq
    · rw [heq]; ring
    · simp
  simp_rw [hconv]
  rw [unifK_sum]
  simp_rw [unifK_smul, prob_lenK_eq k _ h1 h2, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

lemma prob_sameCycle {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    unifK k (fun π => if π.SameCycle a b then (1 : ℝ) else 0) = 1 / 2 := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0; exact hab (Fin.ext (by omega))
    let b₀ : Fin n := ⟨0, hn⟩
    let y₀ : Fin (n + 1) := b₀.succ
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_map_pair hab (Fin.succ_ne_zero b₀).symm
    have hsym : unifK (n + 1) (fun π => if π.SameCycle a b then (1 : ℝ) else 0) =
        unifK (n + 1) (fun π => if π.SameCycle 0 y₀ then (1 : ℝ) else 0) := by
      symm; rw [← unifK_conj (n + 1) σ]
      congr 1; ext π
      have hsc : (σ * π * σ⁻¹).SameCycle 0 y₀ ↔ π.SameCycle a b := by
        dsimp only [y₀]; rw [← hσa, ← hσb, sameCycle_conj_iff]
      simp [hsc]
    rw [hsym, unifK_succ_decomposeFin, Fin.sum_univ_succ]
    have h0 : unifK n (fun e => if (Perm.decomposeFin.symm (0, e)).SameCycle 0 y₀
        then (1 : ℝ) else 0) = 0 := by
      have hzero : ∀ e : Perm (Fin n),
          ¬ (Perm.decomposeFin.symm (0, e)).SameCycle 0 y₀ := fun e hsc => by
        rcases (decomposeFin_symm_sameCycle_zero_succ 0 e b₀).mp hsc with ⟨q, hq, _⟩
        exact Fin.succ_ne_zero q hq.symm
      simp [hzero, unifK]
    rw [h0, zero_add]
    have hterm : ∀ q : Fin n,
        unifK n (fun e => if (Perm.decomposeFin.symm (q.succ, e)).SameCycle 0 y₀
          then (1 : ℝ) else 0) = if q = b₀ then (1 : ℝ) else 1 / 2 := by
      intro q
      have hiff : ∀ e : Perm (Fin n),
          (Perm.decomposeFin.symm (q.succ, e)).SameCycle 0 y₀ ↔ e.SameCycle q b₀ := fun e => by
        rw [decomposeFin_symm_sameCycle_zero_succ]
        exact ⟨fun ⟨q', hq', hsc⟩ => by rwa [Fin.succ_injective _ hq'], fun hsc => ⟨q, rfl, hsc⟩⟩
      simp_rw [hiff]
      split_ifs with hqb
      · subst hqb; simp [Perm.SameCycle.refl, unifK_const]
      · exact ih hqb
    simp_rw [hterm]
    have hsum : ∑ q : Fin n, (if q = b₀ then (1 : ℝ) else 1 / 2) = ((n + 1 : ℕ) : ℝ) / 2 := by
      have hsplit : ∑ q : Fin n, (if q = b₀ then (1 : ℝ) else 1 / 2) =
          ∑ q : Fin n, ((1 / 2 : ℝ) + if q = b₀ then (1 / 2 : ℝ) else 0) :=
        sum_congr rfl fun q _ => by split_ifs <;> norm_num
      rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      push_cast; ring
    rw [hsum]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn1]

lemma prob_not_sameCycle_lenK {k : ℕ} {a b : Fin k} (hab : a ≠ b)
    {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h2 : 1 ≤ ℓ₂) (hsum : ℓ₁ + ℓ₂ ≤ k) :
    unifK k (fun π => if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂
      then (1 : ℝ) else 0) = 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
  induction k generalizing ℓ₁ ℓ₂ with
  | zero => omega
  | succ n ih =>
    have hn : 0 < n := by omega
    let b₀ : Fin n := ⟨0, hn⟩
    let y₀ : Fin (n + 1) := b₀.succ
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_map_pair hab (Fin.succ_ne_zero b₀).symm
    have hsym : unifK (n + 1) (fun π => if ¬ π.SameCycle a b ∧ lenK (n + 1) π a = ℓ₁ ∧
        lenK (n + 1) π b = ℓ₂ then (1 : ℝ) else 0) =
        unifK (n + 1) (fun π => if ¬ π.SameCycle 0 y₀ ∧ lenK (n + 1) π 0 = ℓ₁ ∧
        lenK (n + 1) π y₀ = ℓ₂ then (1 : ℝ) else 0) := by
      symm; rw [← unifK_conj (n + 1) σ]
      congr 1; ext π
      have hsc : (σ * π * σ⁻¹).SameCycle 0 y₀ ↔ π.SameCycle a b := by
        dsimp only [y₀]; rw [← hσa, ← hσb, sameCycle_conj_iff]
      have hl1 : lenK (n + 1) (σ * π * σ⁻¹) 0 = lenK (n + 1) π a := by rw [← hσa, lenK_conj]
      have hl2 : lenK (n + 1) (σ * π * σ⁻¹) y₀ = lenK (n + 1) π b := by
        dsimp only [y₀]; rw [← hσb, lenK_conj]
      simp [hsc, hl1, hl2]
    rw [hsym, unifK_succ_decomposeFin, Fin.sum_univ_succ]
    simp only [Nat.add_sub_cancel]
    have h0 : unifK n (fun e =>
        if ¬ (Perm.decomposeFin.symm (0, e)).SameCycle 0 y₀ ∧
          lenK (n + 1) (Perm.decomposeFin.symm (0, e)) 0 = ℓ₁ ∧
          lenK (n + 1) (Perm.decomposeFin.symm (0, e)) y₀ = ℓ₂ then (1 : ℝ) else 0) =
        if 1 = ℓ₁ then 1 / (n : ℝ) else 0 := by
      have hne : ∀ e : Perm (Fin n),
          ¬ ∃ q : Fin n, (0 : Fin (n + 1)) = q.succ ∧ e.SameCycle q b₀ :=
        fun _ ⟨q, hq, _⟩ => Fin.succ_ne_zero q hq.symm
      have hrw : ∀ e : Perm (Fin n),
          (if ¬ (Perm.decomposeFin.symm (0, e)).SameCycle 0 y₀ ∧
            lenK (n + 1) (Perm.decomposeFin.symm (0, e)) 0 = ℓ₁ ∧
            lenK (n + 1) (Perm.decomposeFin.symm (0, e)) y₀ = ℓ₂ then (1 : ℝ) else 0) =
          if 1 = ℓ₁ ∧ lenK n e b₀ = ℓ₂ then (1 : ℝ) else 0 := fun e => by
        simp [y₀, decomposeFin_symm_sameCycle_zero_succ, decomposeFin_symm_lenK_zero,
          decomposeFin_symm_lenK_succ, hne e]
      simp_rw [hrw]
      split_ifs with h1ℓ
      · subst h1ℓ; simp only [true_and]; exact prob_lenK_eq n b₀ h2 (by omega)
      · simp [h1ℓ, unifK]
    have hs : ∀ q : Fin n, unifK n (fun e =>
        if ¬ (Perm.decomposeFin.symm (q.succ, e)).SameCycle 0 y₀ ∧
          lenK (n + 1) (Perm.decomposeFin.symm (q.succ, e)) 0 = ℓ₁ ∧
          lenK (n + 1) (Perm.decomposeFin.symm (q.succ, e)) y₀ = ℓ₂ then (1 : ℝ) else 0) =
        if 1 = ℓ₁ ∨ q = b₀ then 0 else 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      intro q
      have hrw : ∀ e : Perm (Fin n),
          (if ¬ (Perm.decomposeFin.symm (q.succ, e)).SameCycle 0 y₀ ∧
            lenK (n + 1) (Perm.decomposeFin.symm (q.succ, e)) 0 = ℓ₁ ∧
            lenK (n + 1) (Perm.decomposeFin.symm (q.succ, e)) y₀ = ℓ₂ then (1 : ℝ) else 0) =
          if ¬ e.SameCycle q b₀ ∧ lenK n e q + 1 = ℓ₁ ∧
            (if e.SameCycle q b₀ then lenK n e b₀ + 1 else lenK n e b₀) = ℓ₂ then (1 : ℝ) else 0 :=
        fun e => by
          have hiff : (∃ q' : Fin n, q.succ = q'.succ ∧ e.SameCycle q' b₀) ↔ e.SameCycle q b₀ :=
            ⟨fun ⟨q', hq', hsc⟩ => by rwa [Fin.succ_injective _ hq'], fun hsc => ⟨q, rfl, hsc⟩⟩
          simp only [y₀, decomposeFin_symm_sameCycle_zero_succ, decomposeFin_symm_lenK_zero,
            decomposeFin_symm_lenK_succ, Fin.cases_succ, hiff]
      simp_rw [hrw]
      split_ifs with hbad
      · rcases hbad with rfl | rfl
        · have hfl : ∀ e : Perm (Fin n), lenK n e q ≠ 0 := fun e => ne_of_gt (lenK_pos n e q)
          simp [hfl, unifK]
        · simp [Perm.SameCycle.refl, unifK]
      · push Not at hbad
        have h2ℓ : 2 ≤ ℓ₁ := by omega
        have heq : (fun e : Perm (Fin n) =>
            if ¬ e.SameCycle q b₀ ∧ lenK n e q + 1 = ℓ₁ ∧
              (if e.SameCycle q b₀ then lenK n e b₀ + 1 else lenK n e b₀) = ℓ₂ then (1 : ℝ) else 0) =
            (fun e => if ¬ e.SameCycle q b₀ ∧ lenK n e q = ℓ₁ - 1 ∧ lenK n e b₀ = ℓ₂
              then (1 : ℝ) else 0) := by
          ext e
          by_cases hsc : e.SameCycle q b₀
          · simp [hsc]
          · simp only [hsc, not_false_eq_true, ↓reduceIte, true_and]
            congr 1; exact propext (by omega)
        rw [heq]; exact ih hbad.2 (by omega) h2 (by omega)
    rw [h0, sum_congr rfl fun q _ => hs q]
    split_ifs with h1ℓ
    · simp only [h1ℓ, true_or, ↓reduceIte, sum_const_zero, add_zero]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn1, hn0]
    · have h1f : ∀ q : Fin n, (1 = ℓ₁ ∨ q = b₀) ↔ q = b₀ :=
        fun q => ⟨fun h => h.resolve_left h1ℓ, Or.inr⟩
      simp_rw [h1f]; rw [zero_add]
      have hn2 : 2 ≤ n := by omega
      have hcard : (Finset.univ.filter (fun q : Fin n => ¬ q = b₀)).card = n - 1 := by
        rw [Finset.filter_ne', card_erase_of_mem (mem_univ b₀),
          card_univ, Fintype.card_fin]
      rw [Finset.sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, hcard]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnp1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0, hn1, hnp1]

lemma exp_count_distinct_cycle_pairs (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h2 : 1 ≤ ℓ₂) :
    unifK k (fun π =>
      ∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
        if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
      if ℓ₁ + ℓ₂ ≤ k then 1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) else 0 := by
  split_ifs with hle
  · have hconv : ∀ π : Perm (Fin k),
        (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) =
        ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
          (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
            (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0) := by
      intro π
      have hbi : ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
          (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
            (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0) =
          ∑ a : Fin k, ∑ b : Fin k,
            (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
              (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0) :=
        sum_congr rfl fun a _ => by
          rw [← Finset.sum_erase_add _ _ (mem_univ a)]; simp [Perm.SameCycle.refl]
      rw [hbi, ← sum_cyclesOf_biUnion π]
      refine sum_congr rfl fun C₁ hC₁ => ?_
      have hinner : ∀ a ∈ C₁,
          (∑ b : Fin k, (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
            (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0)) =
          ∑ C₂ ∈ (cyclesOf π).erase C₁, ∑ _b ∈ C₂,
            (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
              (if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) := by
        intro a ha
        rw [← sum_cyclesOf_biUnion π, ← Finset.sum_erase_add _ _ hC₁]
        have hdiag : ∑ b ∈ C₁, (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
            (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun b hb => by
            rcases mem_image.mp hC₁ with ⟨y, _, rfl⟩
            have hab : π.SameCycle a b := (mem_orbitOf.mp ha).symm.trans (mem_orbitOf.mp hb)
            simp [hab]
        rw [hdiag, add_zero]
        refine sum_congr rfl fun C₂ hC₂ => sum_congr rfl fun b hb => ?_
        have hC₂m := Finset.mem_of_mem_erase hC₂
        have hns : ¬ π.SameCycle a b := fun hsc => by
          rcases mem_image.mp hC₁ with ⟨y₁, _, rfl⟩
          rcases mem_image.mp hC₂m with ⟨y₂, _, rfl⟩
          exact Finset.ne_of_mem_erase hC₂
            (orbitOf_eq_iff.mpr ((mem_orbitOf.mp ha).trans (hsc.trans (mem_orbitOf.mp hb).symm)).symm)
        rw [← card_cycle_eq_lenK hC₁ ha, ← card_cycle_eq_lenK hC₂m hb]
        simp [hns]
      symm
      rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul, mul_sum]
      refine sum_congr rfl fun C₂ _ => ?_
      rw [sum_const, nsmul_eq_mul]
      split_ifs with hc
      · rcases hc with ⟨hc1, hc2⟩; rw [hc1, hc2]
        have h10 : (ℓ₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h20 : (ℓ₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [h10, h20]
      · simp
    simp_rw [hconv]
    rw [unifK_sum]
    have hterm : ∀ a : Fin k, unifK k (fun π => ∑ b ∈ Finset.univ.erase a,
        (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
          (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0)) =
        ((k - 1 : ℕ) : ℝ) * ((1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) * (1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)))) := by
      intro a
      rw [unifK_sum]
      have hb : ∀ b ∈ Finset.univ.erase a, unifK k (fun π => (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) *
          (if ¬ π.SameCycle a b ∧ lenK k π a = ℓ₁ ∧ lenK k π b = ℓ₂ then (1 : ℝ) else 0)) =
          (1 / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))) * (1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) := fun b hb => by
        rw [unifK_smul, prob_not_sameCycle_lenK (Finset.ne_of_mem_erase hb).symm h1 h2 hle]
      rw [sum_congr rfl hb, sum_const, card_erase_of_mem (mem_univ a),
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0, hk1]
  · have hzero : ∀ π : Perm (Fin k),
        (∑ C₁ ∈ cyclesOf π, ∑ C₂ ∈ (cyclesOf π).erase C₁,
          if C₁.card = ℓ₁ ∧ C₂.card = ℓ₂ then (1 : ℝ) else 0) = 0 := fun π =>
      sum_eq_zero fun C₁ hC₁ => sum_eq_zero fun C₂ hC₂ => by
        rw [if_neg]; rintro ⟨hc1, hc2⟩
        have hdisj := orbitOf_disjoint_of_ne hC₁ (Finset.mem_of_mem_erase hC₂)
          (Finset.ne_of_mem_erase hC₂).symm
        have hcard : (C₁ ∪ C₂).card ≤ k :=
          (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin k))
        rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hcard; exact hle hcard
    simp only [hzero, unifK, sum_const_zero, mul_zero]

def hitCycles {k : ℕ} (π : Perm (Fin k)) (S : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  (cyclesOf π).filter (fun C => (C ∩ S).Nonempty)

private lemma hitCycles_eq_image {k : ℕ} (π : Perm (Fin k)) (S : Finset (Fin k)) :
    hitCycles π S = S.image (orbitOf π) := by
  ext C
  simp only [hitCycles, mem_filter, mem_image]
  constructor
  · rintro ⟨hC, ⟨x, hx⟩⟩
    rcases Finset.mem_inter.mp hx with ⟨hxC, hxS⟩
    rcases mem_image.mp hC with ⟨z, _, rfl⟩
    exact ⟨x, hxS, orbitOf_eq_of_sameCycle (mem_orbitOf.mp hxC)⟩
  · rintro ⟨x, hxS, rfl⟩
    exact ⟨mem_image_of_mem _ (mem_univ _),
      ⟨x, Finset.mem_inter.mpr ⟨self_mem_orbitOf π x, hxS⟩⟩⟩

private lemma card_hitCycles_decomposeFin_image_succ {n : ℕ}
    (p : Fin (n + 1)) (e : Perm (Fin n)) (S : Finset (Fin n)) :
    (hitCycles (Perm.decomposeFin.symm (p, e)) (S.image Fin.succ)).card =
      (hitCycles e S).card := by
  set σ := Perm.decomposeFin.symm (p, e)
  rw [hitCycles_eq_image, hitCycles_eq_image, Finset.image_image]
  refine card_bij
    (fun C hC => orbitOf e (Classical.choose (mem_image.mp hC))) ?_ ?_ ?_
  · intro C hC; exact mem_image_of_mem _ (Classical.choose_spec (mem_image.mp hC)).1
  · intro C₁ hC₁ C₂ hC₂ heq
    have h1 := (Classical.choose_spec (mem_image.mp hC₁)).2
    have h2 := (Classical.choose_spec (mem_image.mp hC₂)).2
    rw [← h1, ← h2]
    change orbitOf σ _ = orbitOf σ _
    rw [orbitOf_eq_iff, decomposeFin_symm_sameCycle_succ_succ]
    exact orbitOf_eq_iff.mp heq
  · intro D hD
    rcases mem_image.mp hD with ⟨x, hxS, rfl⟩
    have hm : (orbitOf σ ∘ Fin.succ) x ∈ S.image (orbitOf σ ∘ Fin.succ) :=
      mem_image_of_mem _ hxS
    refine ⟨(orbitOf σ ∘ Fin.succ) x, hm, ?_⟩
    have hy := (Classical.choose_spec (mem_image.mp hm)).2
    exact orbitOf_eq_iff.mpr ((decomposeFin_symm_sameCycle_succ_succ p e _ x).mp
      (orbitOf_eq_iff.mp hy))

private lemma card_cyclesOf_decomposeFin {n : ℕ}
    (p : Fin (n + 1)) (e : Perm (Fin n)) :
    (cyclesOf (Perm.decomposeFin.symm (p, e))).card =
      if p = 0 then (cyclesOf e).card + 1 else (cyclesOf e).card := by
  set σ := Perm.decomposeFin.symm (p, e)
  have hhit : (hitCycles σ (Finset.univ.image Fin.succ)).card = (cyclesOf e).card := by
    rw [card_hitCycles_decomposeFin_image_succ, hitCycles_eq_image]; rfl
  split_ifs with hp
  · subst hp
    have hsplit : cyclesOf σ = insert (orbitOf σ 0) (hitCycles σ (Finset.univ.image Fin.succ)) := by
      ext C; simp only [Finset.mem_insert, hitCycles_eq_image, Finset.image_image, mem_image,
        mem_univ, true_and, Function.comp_apply]
      constructor
      · intro hC
        rcases mem_image.mp hC with ⟨x, _, rfl⟩
        exact Fin.cases (Or.inl rfl) (fun y => Or.inr ⟨y, rfl⟩) x
      · rintro (rfl | ⟨y, rfl⟩)
        · exact mem_image_of_mem _ (mem_univ 0)
        · exact mem_image_of_mem _ (mem_univ y.succ)
    have hnm : orbitOf σ 0 ∉ hitCycles σ (Finset.univ.image Fin.succ) := by
      rw [hitCycles_eq_image, Finset.image_image, mem_image]
      rintro ⟨x, _, hx⟩
      have hsc := (decomposeFin_symm_sameCycle_zero_succ 0 e x).mp (orbitOf_eq_iff.mp hx.symm)
      rcases hsc with ⟨q, hq, _⟩; exact Fin.succ_ne_zero q hq.symm
    rw [hsplit, Finset.card_insert_of_notMem hnm, hhit]
  · have heq : cyclesOf σ = hitCycles σ (Finset.univ.image Fin.succ) := by
      ext C; rw [hitCycles_eq_image, Finset.image_image]
      simp only [cyclesOf, mem_image, mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        refine Fin.cases ?_ (fun y => ⟨y, rfl⟩) x
        obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp
        exact ⟨q, (orbitOf_eq_iff.mpr ((decomposeFin_symm_sameCycle_zero_succ q.succ e q).mpr
          ⟨q, rfl, Perm.SameCycle.refl e q⟩)).symm⟩
      · rintro ⟨y, rfl⟩; exact ⟨y.succ, rfl⟩
    rw [heq, hhit]

lemma exp_two_pow_cyclesOf (k : ℕ) :
    unifK k (fun π => (2 : ℝ) ^ (cyclesOf π).card) = (k : ℝ) + 1 := by
  induction k with
  | zero =>
    have h : ∀ π : Perm (Fin 0), (cyclesOf π).card = 0 := fun π => by
      simp [cyclesOf]
    simp [h, unifK_const]
  | succ n ih =>
    rw [unifK_succ_decomposeFin]
    simp_rw [card_cyclesOf_decomposeFin]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, pow_succ, Fin.succ_ne_zero]
    have h0 : unifK n (fun e => (2 : ℝ) ^ (cyclesOf e).card * 2) = 2 * ((n : ℝ) + 1) := by
      have : (fun e : Perm (Fin n) => (2 : ℝ) ^ (cyclesOf e).card * 2) =
          fun e => 2 * (2 : ℝ) ^ (cyclesOf e).card := by ext e; ring
      rw [this, unifK_smul, ih]
    rw [h0]
    simp_rw [ih, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn1]; ring

lemma hitCycles_conj {k : ℕ} (σ π : Perm (Fin k)) (S : Finset (Fin k)) :
    (hitCycles (σ * π * σ⁻¹) (S.image σ)).card = (hitCycles π S).card := by
  rw [hitCycles_eq_image, hitCycles_eq_image, Finset.image_image]
  refine card_bij
    (fun C hC => orbitOf π (Classical.choose (mem_image.mp hC))) ?_ ?_ ?_
  · intro C hC; exact mem_image_of_mem _ (Classical.choose_spec (mem_image.mp hC)).1
  · intro C₁ hC₁ C₂ hC₂ heq
    have h1 := (Classical.choose_spec (mem_image.mp hC₁)).2
    have h2 := (Classical.choose_spec (mem_image.mp hC₂)).2
    rw [← h1, ← h2]
    change orbitOf (σ * π * σ⁻¹) _ = orbitOf (σ * π * σ⁻¹) _
    rw [orbitOf_eq_iff, sameCycle_conj_iff]
    exact orbitOf_eq_iff.mp heq
  · intro D hD
    rcases mem_image.mp hD with ⟨x, hxS, rfl⟩
    have hm : (orbitOf (σ * π * σ⁻¹) ∘ σ) x ∈ S.image (orbitOf (σ * π * σ⁻¹) ∘ σ) :=
      mem_image_of_mem _ hxS
    refine ⟨(orbitOf (σ * π * σ⁻¹) ∘ σ) x, hm, ?_⟩
    have hy := (Classical.choose_spec (mem_image.mp hm)).2
    exact orbitOf_eq_iff.mpr ((sameCycle_conj_iff σ π _ x).mp (orbitOf_eq_iff.mp hy))

lemma exp_two_pow_hitCycles (k : ℕ) (S : Finset (Fin k)) :
    unifK k (fun π => (2 : ℝ) ^ (hitCycles π S).card) = (S.card : ℝ) + 1 := by
  induction k with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS
    have h0 : ∀ π : Perm (Fin 0), (hitCycles π ∅).card = 0 := fun π => by
      rw [hitCycles_eq_image]; simp
    simp [h0, unifK_const]
  | succ n ih =>
    by_cases hfull : S = Finset.univ
    · subst hfull
      have h : ∀ π : Perm (Fin (n + 1)), hitCycles π Finset.univ = cyclesOf π :=
        fun π => hitCycles_eq_image π Finset.univ
      simp_rw [h, card_univ, Fintype.card_fin]
      exact exp_two_pow_cyclesOf (n + 1)
    · obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1), a ∉ S := by
        by_contra hall; push Not at hall
        exact hfull (Finset.eq_univ_iff_forall.mpr hall)
      let σ : Perm (Fin (n + 1)) := swap a 0
      have h0not : (0 : Fin (n + 1)) ∉ S.image σ := by
        rintro hm; rcases mem_image.mp hm with ⟨x, hxS, hx0⟩
        exact ha ((σ.injective (hx0.trans (swap_apply_left a 0).symm)) ▸ hxS)
      let S' : Finset (Fin n) := Finset.univ.filter (fun x => x.succ ∈ S.image σ)
      have hS'_img : S'.image Fin.succ = S.image σ := by
        ext y
        rw [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (mem_filter.mp hx).2
        · intro hy
          obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.mpr (fun h0 => h0not (h0 ▸ hy))
          exact ⟨x, mem_filter.mpr ⟨mem_univ x, hy⟩, rfl⟩
      have hcard : S'.card = S.card := by
        rw [← Finset.card_image_of_injective S' (Fin.succ_injective n), hS'_img,
          Finset.card_image_of_injective S σ.injective]
      have hconj : unifK (n + 1) (fun π => (2 : ℝ) ^ (hitCycles π S).card) =
          unifK (n + 1) (fun π => (2 : ℝ) ^ (hitCycles π (S.image σ)).card) := by
        symm; rw [← unifK_conj (n + 1) σ]
        congr 1; ext π; rw [hitCycles_conj]
      rw [hconj, ← hS'_img, unifK_succ_decomposeFin]
      simp_rw [card_hitCycles_decomposeFin_image_succ, ih S', hcard]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn1]

/-! ## Section 6: Sorting Contractions in `ℓ_2` and `ℓ_∞` -/

private def invCount {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ π p.2 < π p.1)).card

private lemma exists_adj_inversion {n : ℕ} (π : Perm (Fin n)) (hne : π ≠ 1) :
    ∃ (i : Fin n) (h : i.val + 1 < n), π ⟨i.val + 1, h⟩ < π i := by
  by_contra hno; push Not at hno
  have hmono : Monotone π := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ (ha : a.val + d < n), π a ≤ π ⟨a.val + d, ha⟩ := by
      intro d; induction d with
      | zero => intro ha; simp
      | succ d ih =>
        intro ha
        have h1 := ih (by omega)
        have h2 := hno ⟨a.val + d, by omega⟩ (show a.val + d + 1 < n by omega)
        exact h1.trans h2
    have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext (Nat.add_sub_of_le hab)
    have hres := hstep (b.val - a.val) (by omega)
    rwa [heq] at hres
  have hstrict : StrictMono π := hmono.strictMono_of_injective π.injective
  have hge : ∀ x : Fin n, x.val ≤ (π x).val := by
    have hind : ∀ (m : ℕ) (hm : m < n), m ≤ (π ⟨m, hm⟩).val := by
      intro m; induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : π ⟨m, by omega⟩ < π ⟨m + 1, hm⟩ := hstrict (Nat.lt_succ_self m)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    intro x; exact hind x.val x.isLt
  have hle : ∀ x : Fin n, (π x).val ≤ x.val := by
    intro x
    have hsum : ∑ y : Fin n, (π y).val = ∑ y : Fin n, y.val :=
      Fintype.sum_equiv π _ _ fun _ => rfl
    by_contra hgt; push Not at hgt
    have := Finset.sum_lt_sum (fun y _ => hge y) ⟨x, mem_univ x, hgt⟩
    omega
  apply hne; ext i; exact le_antisymm (hle i) (hge i)

private lemma invCount_swap_adj {n : ℕ} (π : Perm (Fin n)) (i : Fin n)
    (hi : i.val + 1 < n) (hinv : π ⟨i.val + 1, hi⟩ < π i) :
    invCount (π * swap i ⟨i.val + 1, hi⟩) < invCount π := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Perm (Fin n) := swap i j
  let π' : Perm (Fin n) := π * s
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ π p.2 < π p.1)
  let S' := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ π' p.2 < π' p.1)
  show S'.card < S.card
  have hij : i < j := Nat.lt_succ_self i.val
  have hij_mem : (i, j) ∈ S := by simp [S, j, hij, hinv]
  have hmaps : ∀ p ∈ S', (s p.1, s p.2) ∈ S.erase (i, j) := by
    intro p hp
    simp only [S', mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨hp12, hpinv⟩
    have hneq_ij : p ≠ (i, j) := fun heq => by
      rw [heq] at hpinv
      simp only [π', s, Perm.coe_mul, Function.comp_apply, swap_apply_left,
        swap_apply_right] at hpinv
      exact lt_asymm hinv hpinv
    have hneq_ji : (s p.1, s p.2) ≠ (i, j) := fun heq => by
      have hp1 : p.1 = j := s.injective ((congrArg Prod.fst heq).trans (swap_apply_right i j).symm)
      have hp2 : p.2 = i := s.injective ((congrArg Prod.snd heq).trans (swap_apply_left i j).symm)
      rw [hp1, hp2] at hp12; exact lt_asymm hij hp12
    refine mem_erase.mpr ⟨hneq_ji, ?_⟩
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨?_, hpinv⟩
    by_cases h1i : p.1 = i
    · have h2j : p.2 ≠ j := fun h => hneq_ij (Prod.ext h1i h)
      have h2gt : j < p.2 := show i.val + 1 < p.2.val by
        have h1 : i.val < p.2.val := h1i ▸ hp12
        have h2 : p.2.val ≠ i.val + 1 := fun h => h2j (Fin.ext h)
        omega
      rw [h1i, swap_apply_left, swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hij h2gt)) h2j]
      exact h2gt
    · by_cases h1j : p.1 = j
      · have h2gt : j < p.2 := h1j ▸ hp12
        rw [h1j, swap_apply_right,
          swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hij h2gt)) (ne_of_gt h2gt)]
        exact lt_trans hij h2gt
      · rw [swap_apply_of_ne_of_ne h1i h1j]
        by_cases h2i : p.2 = i
        · rw [h2i, swap_apply_left]; exact lt_trans (h2i ▸ hp12) hij
        · by_cases h2j : p.2 = j
          · rw [h2j, swap_apply_right]
            have h1 : p.1.val < i.val + 1 := by change p.1.val < j.val; rw [← h2j]; exact hp12
            have h2 : p.1.val ≠ i.val := fun h => h1i (Fin.ext h)
            exact show p.1.val < i.val by omega
          · rw [swap_apply_of_ne_of_ne h2i h2j]; exact hp12
  have hinj : Set.InjOn (fun p : Fin n × Fin n => (s p.1, s p.2)) S' := fun _ _ _ _ h =>
    Prod.ext (s.injective (congrArg Prod.fst h)) (s.injective (congrArg Prod.snd h))
  calc S'.card ≤ (S.erase (i, j)).card := card_le_card_of_injOn _ hmaps hinj
    _ = S.card - 1 := card_erase_of_mem hij_mem
    _ < S.card := Nat.sub_lt (Finset.card_pos.mpr ⟨(i, j), hij_mem⟩) Nat.one_pos

lemma rearrangement_le {n : ℕ} {u w : Fin n → ℝ} (hu : Monotone u) (hw : Monotone w)
    (π : Perm (Fin n)) :
    ∑ i : Fin n, u i * w (π i) ≤ ∑ i : Fin n, u i * w i := by
  suffices h : ∀ m : ℕ, ∀ π : Perm (Fin n), invCount π = m →
      ∑ i : Fin n, u i * w (π i) ≤ ∑ i : Fin n, u i * w i from h (invCount π) π rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro π hm
    by_cases h1 : π = 1
    · subst h1; simp
    · obtain ⟨i, hi, hinv⟩ := exists_adj_inversion π h1
      let j : Fin n := ⟨i.val + 1, hi⟩
      let π' := π * swap i j
      have hlt : invCount π' < m := hm ▸ invCount_swap_adj π i hi hinv
      have hstep : ∑ r : Fin n, u r * w (π r) ≤ ∑ r : Fin n, u r * w (π' r) := by
        have hij : i ≠ j := ne_of_lt (Nat.lt_succ_self i.val)
        have hdiff : ∑ r : Fin n, u r * w (π' r) - ∑ r : Fin n, u r * w (π r) =
            (u j - u i) * (w (π i) - w (π j)) := by
          rw [← sum_sub_distrib, ← Finset.add_sum_erase _ _ (mem_univ i),
            ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
          have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
              (u r * w (π' r) - u r * w (π r)) = 0 :=
            sum_eq_zero fun r hr => by
              have hrj : r ≠ j := (mem_erase.mp hr).1
              have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
              simp [π', swap_apply_of_ne_of_ne hri hrj]
          rw [hrest, add_zero]
          simp only [π', Perm.coe_mul, Function.comp_apply, swap_apply_left,
            swap_apply_right]; ring
        have hnn : 0 ≤ (u j - u i) * (w (π i) - w (π j)) :=
          mul_nonneg (sub_nonneg.mpr (hu (le_of_lt (Nat.lt_succ_self i.val))))
            (sub_nonneg.mpr (hw (le_of_lt hinv)))
        linarith
      exact hstep.trans (ih (invCount π') hlt π' rfl)

noncomputable def sortAsc {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := v ∘ Tuple.sort v

lemma sortAsc_monotone {n : ℕ} (v : Fin n → ℝ) : Monotone (sortAsc v) := Tuple.monotone_sort v

lemma sortAsc_perm {n : ℕ} (v : Fin n → ℝ) : ∃ σ : Perm (Fin n), sortAsc v = v ∘ σ :=
  ⟨Tuple.sort v, rfl⟩

private lemma card_fin_gt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => i.val < j.val)).card = n - 1 - i.val := by
  have heq : Finset.univ.filter (fun j : Fin n => i.val < j.val) =
      (Finset.Ioo i.val n).attach.image (fun x => ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ioo]
    exact ⟨fun h => ⟨j.val, ⟨h, j.isLt⟩, rfl⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => h2 ▸ h1⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ioo]; omega

private lemma card_fin_ge {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
  have heq : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) =
      (Finset.Ico i.val n).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico]
    exact ⟨fun h => ⟨j.val, ⟨h, j.isLt⟩, rfl⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => h2 ▸ h1⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico]

private lemma card_filter_comp_perm {n : ℕ} (v : Fin n → ℝ) (σ : Perm (Fin n)) (P : ℝ → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun j : Fin n => P (v (σ j)))).card =
      (Finset.univ.filter (fun j : Fin n => P (v j))).card := by
  refine card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro _ _ _ _ h; exact σ.injective h
  · intro y hy
    refine ⟨σ⁻¹ y, ?_, by rw [Perm.inv_def, Equiv.apply_symm_apply]⟩
    simpa [Perm.inv_def, Equiv.apply_symm_apply] using hy

lemma sortAsc_eq_of_monotone_perm {n : ℕ} {v : Fin n → ℝ} {σ : Perm (Fin n)}
    (hmono : Monotone (v ∘ σ)) : v ∘ σ = sortAsc v := by
  have hle : ∀ (u w : Fin n → ℝ) (σ₁ σ₂ : Perm (Fin n)),
      u = v ∘ σ₁ → w = v ∘ σ₂ → Monotone u → Monotone w → ∀ i, u i ≤ w i := by
    intro u w σ₁ σ₂ hu hw hmu hmw i
    by_contra hgt; push Not at hgt
    have hc1 : (Finset.univ.filter (fun j : Fin n => w i < u j)).card =
        (Finset.univ.filter (fun j : Fin n => w i < w j)).card := by
      have h1 : (Finset.univ.filter (fun j : Fin n => w i < u j)).card =
          (Finset.univ.filter (fun j : Fin n => w i < v j)).card := by
        simpa [hu] using card_filter_comp_perm v σ₁ (fun x => w i < x)
      have h2 : (Finset.univ.filter (fun j : Fin n => w i < w j)).card =
          (Finset.univ.filter (fun j : Fin n => w i < v j)).card := by
        simpa [hw] using card_filter_comp_perm v σ₂ (fun x => w i < x)
      rw [h1, h2]
    have hge : n - i.val ≤ (Finset.univ.filter (fun j : Fin n => w i < u j)).card := by
      rw [← card_fin_ge i]
      exact card_le_card fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hgt (hmu hj)
    have hlt : (Finset.univ.filter (fun j : Fin n => w i < w j)).card ≤ n - 1 - i.val := by
      rw [← card_fin_gt i]
      exact card_le_card fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_contra hle'; exact not_lt_of_ge (hmw (Nat.le_of_not_lt hle')) hj
    omega
  ext i
  exact le_antisymm
    (hle (v ∘ σ) (sortAsc v) σ (Tuple.sort v) rfl rfl hmono (sortAsc_monotone v) i)
    (hle (sortAsc v) (v ∘ σ) (Tuple.sort v) σ rfl rfl (sortAsc_monotone v) hmono i)

lemma sortAsc_comp_monotone {n : ℕ} (v : Fin n → ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    sortAsc (φ ∘ v) = φ ∘ sortAsc v :=
  (sortAsc_eq_of_monotone_perm (hφ.comp (sortAsc_monotone v))).symm

lemma sortAsc_sum_sq_sub_le {n : ℕ} (v w : Fin n → ℝ) :
    ∑ i : Fin n, (sortAsc v i - sortAsc w i) ^ 2 ≤ ∑ i : Fin n, (v i - w i) ^ 2 := by
  have hv2 : ∑ i : Fin n, (sortAsc v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 :=
    Fintype.sum_equiv (Tuple.sort v) _ _ fun _ => rfl
  have hw2 : ∑ i : Fin n, (sortAsc w i) ^ 2 = ∑ i : Fin n, (w i) ^ 2 :=
    Fintype.sum_equiv (Tuple.sort w) _ _ fun _ => rfl
  have hrearr : ∑ i : Fin n, v i * w i ≤ ∑ i : Fin n, sortAsc v i * sortAsc w i := by
    let π : Perm (Fin n) := (Tuple.sort w)⁻¹ * (Tuple.sort v)
    have h1 : ∑ i : Fin n, v i * w i = ∑ i : Fin n, sortAsc v i * sortAsc w (π i) :=
      (Fintype.sum_equiv (Tuple.sort v) _ _ fun i => by
        simp [sortAsc, π, Perm.inv_def]).symm
    rw [h1]; exact rearrangement_le (sortAsc_monotone v) (sortAsc_monotone w) π
  have hL : ∑ i : Fin n, (sortAsc v i - sortAsc w i) ^ 2 =
      ∑ i : Fin n, (sortAsc v i) ^ 2 + ∑ i : Fin n, (sortAsc w i) ^ 2 -
      2 * ∑ i : Fin n, sortAsc v i * sortAsc w i := by
    have : ∀ i, (sortAsc v i - sortAsc w i) ^ 2 =
        (sortAsc v i) ^ 2 + (sortAsc w i) ^ 2 - 2 * (sortAsc v i * sortAsc w i) := fun _ => by ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hR : ∑ i : Fin n, (v i - w i) ^ 2 =
      ∑ i : Fin n, (v i) ^ 2 + ∑ i : Fin n, (w i) ^ 2 - 2 * ∑ i : Fin n, v i * w i := by
    have : ∀ i, (v i - w i) ^ 2 = (v i) ^ 2 + (w i) ^ 2 - 2 * (v i * w i) := fun _ => by ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hL, hR, hv2, hw2]; linarith

lemma sortAsc_abs_sub_le {n : ℕ} {v w : Fin n → ℝ} {ε : ℝ}
    (h : ∀ i, |v i - w i| ≤ ε) (i : Fin n) : |sortAsc v i - sortAsc w i| ≤ ε := by
  have hle : ∀ (v w : Fin n → ℝ), (∀ j, v j ≤ w j + ε) → sortAsc v i ≤ sortAsc w i + ε := by
    intro v w hvw
    by_contra hgt; push Not at hgt
    set t := sortAsc w i
    have h1 : n - i.val ≤ (Finset.univ.filter (fun j : Fin n => t + ε < v j)).card := by
      rw [← card_filter_comp_perm v (Tuple.sort v) (fun x => t + ε < x), ← card_fin_ge i]
      exact card_le_card fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hgt (sortAsc_monotone v hj)
    have h2 : (Finset.univ.filter (fun j : Fin n => t + ε < v j)).card ≤
        (Finset.univ.filter (fun j : Fin n => t < w j)).card :=
      card_le_card fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢; linarith [hvw j]
    have h3 : (Finset.univ.filter (fun j : Fin n => t < w j)).card ≤ n - 1 - i.val := by
      rw [← card_filter_comp_perm w (Tuple.sort w) (fun x => t < x), ← card_fin_gt i]
      exact card_le_card fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_contra hle'; exact not_lt_of_ge (sortAsc_monotone w (Nat.le_of_not_lt hle')) hj
    omega
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hle v w (fun j => by linarith [(abs_sub_le_iff.mp (h j)).1])],
         by linarith [hle w v (fun j => by linarith [(abs_sub_le_iff.mp (h j)).2])]⟩

/-! ## Section 7: Central Reconnection Operator `H_m` and Q36 -/

noncomputable def embedPerm {k m : ℕ} (ι : Fin m ↪ Fin k) (ρ : Perm (Fin m)) :
    Perm (Fin k) where
  toFun x := if h : ∃ i, ι i = x then ι (ρ (Classical.choose h)) else x
  invFun x := if h : ∃ i, ι i = x then ι (ρ⁻¹ (Classical.choose h)) else x
  left_inv x := by
    dsimp only
    by_cases h : ∃ i, ι i = x
    · rw [dif_pos h]
      set i := Classical.choose h
      have hi : ι i = x := Classical.choose_spec h
      have h2 : ∃ j, ι j = ι (ρ i) := ⟨ρ i, rfl⟩
      rw [dif_pos h2, ι.injective (Classical.choose_spec h2), Perm.inv_def,
        Equiv.symm_apply_apply, hi]
    · rw [dif_neg h, dif_neg h]
  right_inv x := by
    dsimp only
    by_cases h : ∃ i, ι i = x
    · rw [dif_pos h]
      set i := Classical.choose h
      have hi : ι i = x := Classical.choose_spec h
      have h2 : ∃ j, ι j = ι (ρ⁻¹ i) := ⟨ρ⁻¹ i, rfl⟩
      rw [dif_pos h2, ι.injective (Classical.choose_spec h2), Perm.inv_def,
        Equiv.apply_symm_apply, hi]
    · rw [dif_neg h, dif_neg h]

lemma embedPerm_apply_mem {k m : ℕ} (ι : Fin m ↪ Fin k) (ρ : Perm (Fin m)) (i : Fin m) :
    embedPerm ι ρ (ι i) = ι (ρ i) := by
  change (if h : ∃ j, ι j = ι i then ι (ρ (Classical.choose h)) else ι i) = _
  have h : ∃ j, ι j = ι i := ⟨i, rfl⟩
  rw [dif_pos h, ι.injective (Classical.choose_spec h)]

lemma embedPerm_apply_not_mem {k m : ℕ} (ι : Fin m ↪ Fin k) (ρ : Perm (Fin m))
    {x : Fin k} (hx : ∀ i, ι i ≠ x) : embedPerm ι ρ x = x := by
  change (if h : ∃ j, ι j = x then ι (ρ (Classical.choose h)) else x) = _
  rw [dif_neg (fun ⟨j, hj⟩ => hx j hj)]

lemma embedPerm_one {k m : ℕ} (ι : Fin m ↪ Fin k) : embedPerm ι 1 = 1 := by
  ext x
  by_cases h : ∃ i, ι i = x
  · rcases h with ⟨i, rfl⟩; simp [embedPerm_apply_mem]
  · push Not at h; simp [embedPerm_apply_not_mem ι 1 h]

lemma embedPerm_mul {k m : ℕ} (ι : Fin m ↪ Fin k) (ρ₁ ρ₂ : Perm (Fin m)) :
    embedPerm ι (ρ₁ * ρ₂) = embedPerm ι ρ₁ * embedPerm ι ρ₂ := by
  ext x
  by_cases h : ∃ i, ι i = x
  · rcases h with ⟨i, rfl⟩; simp [embedPerm_apply_mem]
  · push Not at h; simp [embedPerm_apply_not_mem ι _ h]

lemma embedPerm_inv {k m : ℕ} (ι : Fin m ↪ Fin k) (ρ : Perm (Fin m)) :
    (embedPerm ι ρ)⁻¹ = embedPerm ι ρ⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← embedPerm_mul ι ρ⁻¹ ρ, inv_mul_cancel, embedPerm_one])

lemma embedPerm_swap {k m : ℕ} (ι : Fin m ↪ Fin k) (i j : Fin m) :
    embedPerm ι (swap i j) = swap (ι i) (ι j) := by
  ext x
  by_cases h : ∃ r, ι r = x
  · rcases h with ⟨r, rfl⟩
    rw [embedPerm_apply_mem]
    by_cases hri : r = i
    · subst hri; simp
    · by_cases hrj : r = j
      · subst hrj; simp
      · rw [swap_apply_of_ne_of_ne hri hrj,
          swap_apply_of_ne_of_ne (ι.injective.ne hri) (ι.injective.ne hrj)]
  · push Not at h
    rw [embedPerm_apply_not_mem ι _ h, swap_apply_of_ne_of_ne (h i).symm (h j).symm]

lemma embedPerm_liftSucc {k m : ℕ} (ι : Fin (m + 1) ↪ Fin k) (τ : Perm (Fin m)) :
    embedPerm ι (Perm.decomposeFin.symm (0, τ)) =
      embedPerm ((Fin.succEmb m).trans ι) τ := by
  refine Perm.ext fun x => ?_
  by_cases h : ∃ i : Fin (m + 1), ι i = x
  · rcases h with ⟨i, rfl⟩
    rw [embedPerm_apply_mem]
    refine Fin.cases ?_ ?_ i
    · rw [Perm.decomposeFin_symm_apply_zero]
      have hnot : ∀ r : Fin m, ((Fin.succEmb m).trans ι) r ≠ ι 0 :=
        fun r hr => Fin.succ_ne_zero r (ι.injective hr)
      rw [embedPerm_apply_not_mem _ τ hnot]
    · intro r
      rw [Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply]
      exact (embedPerm_apply_mem ((Fin.succEmb m).trans ι) τ r).symm
  · push Not at h
    rw [embedPerm_apply_not_mem ι _ h, embedPerm_apply_not_mem _ τ (fun r => h r.succ)]

noncomputable def H_m (k m : ℕ) (f : Perm (Fin k) → ℝ) (π : Perm (Fin k)) : ℝ :=
  (1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ))) *
    ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ)

lemma card_fin_embedding_pos {k m : ℕ} (hmk : m ≤ k) : 0 < Fintype.card (Fin m ↪ Fin k) :=
  Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hmk⟩

lemma H_m_smul (k m : ℕ) (c : ℝ) (f : Perm (Fin k) → ℝ) :
    H_m k m (fun π => c * f π) = fun π => c * H_m k m f π := by
  ext π; unfold H_m; simp only [← mul_sum]; ring

lemma H_m_sub (k m : ℕ) (f g : Perm (Fin k) → ℝ) :
    H_m k m (fun π => f π - g π) = fun π => H_m k m f π - H_m k m g π := by
  ext π; unfold H_m; simp only [sum_sub_distrib, mul_sub]

lemma H_m_const {k m : ℕ} (hmk : m ≤ k) (c : ℝ) : H_m k m (fun _ => c) = fun _ => c := by
  ext π; unfold H_m
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (Fintype.card (Fin m ↪ Fin k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_fin_embedding_pos hmk))
  have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [h1, h2]

lemma unifK_H_m {k m : ℕ} (hmk : m ≤ k) (f : Perm (Fin k) → ℝ) :
    unifK k (H_m k m f) = unifK k f := by
  unfold H_m
  rw [unifK_smul, unifK_sum]
  simp_rw [unifK_sum, unifK_mul_right, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : (Fintype.card (Fin m ↪ Fin k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_fin_embedding_pos hmk))
  have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [h1, h2]

lemma H_m_self_adjoint (k m : ℕ) (f g : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * H_m k m g π) = unifK k (fun π => H_m k m f π * g π) := by
  have hL : (fun π => f π * H_m k m g π) = fun π =>
      (1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ))) *
        ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), f π * g (π * embedPerm ι ρ) := by
    ext π; unfold H_m; simp_rw [mul_left_comm (f π), mul_sum]
  have hR : (fun π => H_m k m f π * g π) = fun π =>
      (1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ))) *
        ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ) * g π := by
    ext π; unfold H_m; simp_rw [mul_assoc, Finset.sum_mul]
  rw [hL, hR, unifK_smul, unifK_smul, unifK_sum, unifK_sum]
  congr 1
  refine sum_congr rfl fun ι _ => ?_
  rw [unifK_sum, unifK_sum]
  refine Fintype.sum_equiv (Equiv.inv (Perm (Fin m))) _ _ fun ρ => ?_
  have h := unifK_mul_right k (embedPerm ι ρ) (fun π => f (π * embedPerm ι ρ⁻¹) * g π)
  have hsimp : (fun π => f (π * embedPerm ι ρ * embedPerm ι ρ⁻¹) * g (π * embedPerm ι ρ)) =
      fun π => f π * g (π * embedPerm ι ρ) := by
    ext π; rw [mul_assoc, ← embedPerm_mul, mul_inv_cancel, embedPerm_one, mul_one]
  rw [hsimp] at h
  exact h

lemma H_m_comm_K_op (k m : ℕ) (f : Perm (Fin k) → ℝ) :
    H_m k m (K_op k f) = K_op k (H_m k m f) := by
  ext π; unfold H_m K_op
  simp_rw [← mul_sum, ← mul_assoc]
  rw [mul_comm (1 / ((Fintype.card (Fin m ↪ Fin k) : ℝ) * (m.factorial : ℝ)))]
  congr 1
  have hconj : ∀ (γ : Perm (Fin k)) (a b : Fin k),
      γ * swap a b = swap (γ a) (γ b) * γ := by
    intro γ a b
    refine Perm.ext fun x => ?_
    change γ (swap a b x) = swap (γ a) (γ b) (γ x)
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxb : x = b
      · subst hxb; simp
      · rw [swap_apply_of_ne_of_ne hxa hxb,
          swap_apply_of_ne_of_ne (γ.injective.ne hxa) (γ.injective.ne hxb)]
  calc ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), ∑ a : Fin k, ∑ b : Fin k,
        f (π * embedPerm ι ρ * swap a b)
      = ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), ∑ a : Fin k, ∑ b : Fin k,
          f (π * swap a b * embedPerm ι ρ) := by
        refine sum_congr rfl fun ι _ => sum_congr rfl fun ρ _ => ?_
        let γ := embedPerm ι ρ
        refine Fintype.sum_equiv γ _ _ fun a => Fintype.sum_equiv γ _ _ fun b => ?_
        rw [mul_assoc π γ, hconj γ a b, ← mul_assoc π]
    _ = ∑ a : Fin k, ∑ b : Fin k, ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m),
          f (π * swap a b * embedPerm ι ρ) := by
        rw [sum_comm]
        simp_rw [sum_comm (s := (Finset.univ : Finset (Perm (Fin m))))]
        rw [sum_comm]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]

/-! ### Q36: `0 ≤ ⟨f, (I - H_m) f⟩ ≤ 2 * m * ⟨f, (I - K_op) f⟩` -/

private noncomputable def P_ι {k m : ℕ} (ι : Fin m ↪ Fin k) (f : Perm (Fin k) → ℝ)
    (π : Perm (Fin k)) : ℝ :=
  (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ)

private lemma P_ι_var_eq {k m : ℕ} (ι : Fin m ↪ Fin k) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m),
      (f (π * embedPerm ι ρ) - P_ι ι f π) ^ 2) =
    unifK k (fun π => (f π) ^ 2) - unifK k (fun π => f π * P_ι ι f π) := by
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpt : ∀ π, (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m),
      (f (π * embedPerm ι ρ) - P_ι ι f π) ^ 2 =
      P_ι ι (fun τ => (f τ) ^ 2) π - (P_ι ι f π) ^ 2 := by
    intro π
    have hsq : ∀ ρ, (f (π * embedPerm ι ρ) - P_ι ι f π) ^ 2 =
        (f (π * embedPerm ι ρ)) ^ 2 - 2 * P_ι ι f π * f (π * embedPerm ι ρ) +
          (P_ι ι f π) ^ 2 := fun _ => by ring
    simp_rw [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    unfold P_ι; field_simp [hm0]; ring
  have h1 : unifK k (P_ι ι (fun τ => (f τ) ^ 2)) = unifK k (fun π => (f π) ^ 2) := by
    unfold P_ι; rw [unifK_smul, unifK_sum]
    have hshift : ∀ ρ : Perm (Fin m),
        unifK k (fun π => (f (π * embedPerm ι ρ)) ^ 2) = unifK k (fun π => (f π) ^ 2) :=
      fun ρ => unifK_mul_right k (embedPerm ι ρ) (fun π => (f π) ^ 2)
    simp_rw [hshift, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  have hinv : ∀ π (ρ : Perm (Fin m)), P_ι ι f (π * embedPerm ι ρ) = P_ι ι f π := by
    intro π ρ; unfold P_ι; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun τ => ?_
    change f (π * embedPerm ι ρ * embedPerm ι τ) = f (π * embedPerm ι (ρ * τ))
    rw [embedPerm_mul, mul_assoc]
  have h2 : unifK k (fun π => (P_ι ι f π) ^ 2) = unifK k (fun π => f π * P_ι ι f π) := by
    have hrew : (fun π => (P_ι ι f π) ^ 2) = fun π =>
        (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m),
          f (π * embedPerm ι ρ) * P_ι ι f (π * embedPerm ι ρ) := by
      ext π; simp_rw [hinv, ← Finset.sum_mul, ← mul_assoc]; rw [sq]; rfl
    rw [hrew, unifK_smul, unifK_sum]
    have hshift : ∀ ρ : Perm (Fin m),
        unifK k (fun π => f (π * embedPerm ι ρ) * P_ι ι f (π * embedPerm ι ρ)) =
        unifK k (fun π => f π * P_ι ι f π) :=
      fun ρ => unifK_mul_right k (embedPerm ι ρ) (fun π => f π * P_ι ι f π)
    simp_rw [hshift, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  simp_rw [hpt]; rw [unifK_sub, h1, h2]

private lemma dirichlet_H_m_eq_avg_var {k m : ℕ} (hmk : m ≤ k) (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * (f π - H_m k m f π)) =
      (1 / (Fintype.card (Fin m ↪ Fin k) : ℝ)) * ∑ ι : Fin m ↪ Fin k,
        unifK k (fun π =>
          (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m),
            (f (π * embedPerm ι ρ) - P_ι ι f π) ^ 2) := by
  have hsum : ∑ ι : Fin m ↪ Fin k, unifK k (fun π =>
      (1 / (m.factorial : ℝ)) * ∑ ρ : Perm (Fin m), (f (π * embedPerm ι ρ) - P_ι ι f π) ^ 2) =
      (Fintype.card (Fin m ↪ Fin k) : ℝ) * unifK k (fun π => (f π) ^ 2) -
      ∑ ι : Fin m ↪ Fin k, unifK k (fun π => f π * P_ι ι f π) := by
    rw [sum_congr rfl fun ι _ => P_ι_var_eq ι f, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul]
  rw [hsum, mul_sub]
  have hc0 : (Fintype.card (Fin m ↪ Fin k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_fin_embedding_pos hmk))
  have h1 : unifK k (fun π => f π * (f π - H_m k m f π)) =
      unifK k (fun π => (f π) ^ 2) - unifK k (fun π => f π * H_m k m f π) := by
    have : (fun π => f π * (f π - H_m k m f π)) = fun π => (f π) ^ 2 - f π * H_m k m f π := by
      ext π; ring
    rw [this, unifK_sub]
  have hL : (1 / (Fintype.card (Fin m ↪ Fin k) : ℝ)) *
      ((Fintype.card (Fin m ↪ Fin k) : ℝ) * unifK k (fun π => (f π) ^ 2)) =
      unifK k (fun π => (f π) ^ 2) := by field_simp [hc0]
  have hR : (1 / (Fintype.card (Fin m ↪ Fin k) : ℝ)) *
      ∑ ι : Fin m ↪ Fin k, unifK k (fun π => f π * P_ι ι f π) =
      unifK k (fun π => f π * H_m k m f π) := by
    rw [← unifK_sum, ← unifK_smul]
    congr 1; ext π; unfold H_m P_ι
    have hinner : ∑ ι : Fin m ↪ Fin k, f π * ((1 / (m.factorial : ℝ)) *
        ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ)) =
        f π * ((1 / (m.factorial : ℝ)) *
          ∑ ι : Fin m ↪ Fin k, ∑ ρ : Perm (Fin m), f (π * embedPerm ι ρ)) := by
      rw [mul_sum, mul_sum]
    rw [hinner]; ring
  rw [h1, hL, hR]

lemma H_m_dirichlet_nonneg {k m : ℕ} (hmk : m ≤ k) (f : Perm (Fin k) → ℝ) :
    0 ≤ unifK k (fun π => f π * (f π - H_m k m f π)) := by
  rw [dirichlet_H_m_eq_avg_var hmk]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => unifK_nonneg fun _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma card_emb_tail_fiber {k m : ℕ} (hmk : m + 1 ≤ k) (ι' : Fin m ↪ Fin k) :
    ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
      (fun ι => (Fin.succEmb m).trans ι = ι')).card = k - m := by
  let avail : Finset (Fin k) := Finset.univ.filter (fun x => ∀ r : Fin m, ι' r ≠ x)
  have havail : avail.card = k - m := by
    have hcomp : avail = Finset.univ \ (Finset.univ.image ι') := by ext x; simp [avail]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ ι'.injective, card_univ, Fintype.card_fin]
  rw [← havail]
  refine card_bij (fun ι _ => ι 0) ?_ ?_ ?_
  · intro ι hι
    have heq := (mem_filter.mp hι).2
    simp only [avail, mem_filter, mem_univ, true_and]
    intro r hr
    have hr' : ι r.succ = ι 0 := (congrFun (congrArg DFunLike.coe heq) r).trans hr
    exact Fin.succ_ne_zero r (ι.injective hr')
  · intro ι₁ hι₁ ι₂ hι₂ h0
    have heq1 := (mem_filter.mp hι₁).2
    have heq2 := (mem_filter.mp hι₂).2
    refine Function.Embedding.ext fun i => ?_
    refine Fin.cases h0 (fun r => ?_) i
    exact (congrFun (congrArg DFunLike.coe heq1) r).trans
      (congrFun (congrArg DFunLike.coe heq2) r).symm
  · intro x hx
    simp only [avail, mem_filter, mem_univ, true_and] at hx
    let ι : Fin (m + 1) ↪ Fin k :=
      ⟨Fin.cases x ι', fun a b hab => by
        refine Fin.cases (fun h => ?_) (fun a' h => ?_) a hab
        · exact Fin.cases (fun _ => rfl) (fun b' hb' => absurd hb'.symm (hx b')) b h
        · exact Fin.cases (fun hb' => absurd hb' (hx a'))
            (fun b' hb' => congrArg Fin.succ (ι'.injective hb')) b h⟩
    exact ⟨ι, mem_filter.mpr ⟨mem_univ _,
      Function.Embedding.ext fun r => by change Fin.cases x ι' r.succ = ι' r; simp⟩,
      by change Fin.cases x ι' 0 = x; simp⟩

private lemma card_emb_pair_fiber {k m : ℕ} (hmk : m + 1 ≤ k) (j : Fin (m + 1)) (hj : j ≠ 0)
    (x y : Fin k) (hxy : x ≠ y) :
    ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
      (fun ι => ι 0 = x ∧ ι j = y)).card * (k * (k - 1)) =
      Fintype.card (Fin (m + 1) ↪ Fin k) := by
  have hsame : ∀ a b : Fin k, a ≠ b →
      ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter (fun ι => ι 0 = a ∧ ι j = b)).card =
      ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter (fun ι => ι 0 = x ∧ ι j = y)).card := by
    intro a b hab
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_map_pair hab hxy
    refine card_bij (fun ι _ => ι.trans σ.toEmbedding) ?_ ?_ ?_
    · intro ι hι
      rcases (mem_filter.mp hι).2 with ⟨h0, hj'⟩
      simp only [mem_filter, mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨by rw [h0, hσa], by rw [hj', hσb]⟩
    · intro _ _ _ _ heq
      exact Function.Embedding.ext fun i => σ.injective (congrFun (congrArg DFunLike.coe heq) i)
    · intro ι' hι'
      rcases (mem_filter.mp hι').2 with ⟨h0, hj'⟩
      refine ⟨ι'.trans σ⁻¹.toEmbedding, ?_,
        Function.Embedding.ext fun i => by
          change σ (σ⁻¹ (ι' i)) = ι' i; rw [Perm.inv_def, Equiv.apply_symm_apply]⟩
      simp only [mem_filter, mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨by rw [h0, ← hσa, Perm.inv_def, Equiv.symm_apply_apply],
             by rw [hj', ← hσb, Perm.inv_def, Equiv.symm_apply_apply]⟩
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)
  have hpairs_card : pairs.card = k * (k - 1) := by
    have hsplit : pairs = Finset.univ \ (Finset.univ.image (fun a : Fin k => (a, a))) := by
      ext p; simp only [pairs, mem_filter, mem_univ, true_and, Finset.mem_sdiff,
        mem_image, not_exists]
      exact ⟨fun h a ha => h (by rw [← congrArg Prod.fst ha, ← congrArg Prod.snd ha]),
             fun h heq => h p.1 (Prod.ext rfl heq)⟩
    rw [hsplit, Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ,
      Fintype.card_prod, Fintype.card_fin,
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hpart : Fintype.card (Fin (m + 1) ↪ Fin k) =
      ∑ p ∈ pairs, ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
        (fun ι => ι 0 = p.1 ∧ ι j = p.2)).card := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun ι : Fin (m + 1) ↪ Fin k => (ι 0, ι j))
      (fun ι _ => show (ι 0, ι j) ∈ pairs from
        mem_filter.mpr ⟨mem_univ _, ι.injective.ne hj.symm⟩)]
    exact sum_congr rfl fun p _ => congrArg Finset.card (by ext ι; simp [Prod.ext_iff])
  rw [hpart]
  have hconst : ∑ p ∈ pairs, ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
      (fun ι => ι 0 = p.1 ∧ ι j = p.2)).card =
      ∑ _p ∈ pairs, ((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
        (fun ι => ι 0 = x ∧ ι j = y)).card :=
    sum_congr rfl fun p hp => hsame p.1 p.2 (mem_filter.mp hp).2
  rw [hconst, sum_const, smul_eq_mul, hpairs_card, mul_comm]

private lemma perm_var_step (m : ℕ) (F : Perm (Fin (m + 1)) → ℝ) :
    (1 / ((m + 1).factorial : ℝ)) * ∑ σ : Perm (Fin (m + 1)),
      (F σ - (1 / ((m + 1).factorial : ℝ)) * ∑ τ : Perm (Fin (m + 1)), F τ) ^ 2 ≤
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1),
      ((1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
        (F (Perm.decomposeFin.symm (w, τ)) -
          (1 / (m.factorial : ℝ)) * ∑ τ' : Perm (Fin m),
            F (Perm.decomposeFin.symm (w, τ'))) ^ 2) +
    (1 / (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) *
      ∑ σ : Perm (Fin (m + 1)), ∑ j : Fin (m + 1),
        (F σ - F (σ * swap 0 j)) ^ 2 := by
  let μ : Fin (m + 1) → ℝ := fun w =>
    (1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m), F (Perm.decomposeFin.symm (w, τ))
  let M : ℝ := (1 / ((m + 1).factorial : ℝ)) * ∑ τ : Perm (Fin (m + 1)), F τ
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hM : M = (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), μ w := by
    unfold M μ
    rw [← Fintype.sum_equiv Perm.decomposeFin.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul, one_div_mul_one_div]
  have htot :
      (1 / ((m + 1).factorial : ℝ)) * ∑ σ : Perm (Fin (m + 1)), (F σ - M) ^ 2 =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1),
        ((1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
          (F (Perm.decomposeFin.symm (w, τ)) - μ w) ^ 2) +
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), (μ w - M) ^ 2 := by
    rw [← Fintype.sum_equiv Perm.decomposeFin.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsplit : ∀ w : Fin (m + 1),
        (1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
          (F (Perm.decomposeFin.symm (w, τ)) - M) ^ 2 =
        (1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
          (F (Perm.decomposeFin.symm (w, τ)) - μ w) ^ 2 + (μ w - M) ^ 2 := by
      intro w
      have hsq : ∀ τ : Perm (Fin m),
          (F (Perm.decomposeFin.symm (w, τ)) - M) ^ 2 =
          (F (Perm.decomposeFin.symm (w, τ)) - μ w) ^ 2 +
          2 * (μ w - M) * (F (Perm.decomposeFin.symm (w, τ)) - μ w) + (μ w - M) ^ 2 :=
        fun _ => by ring
      simp_rw [hsq, sum_add_distrib, ← mul_sum, sum_sub_distrib,
        sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hz : ∑ τ : Perm (Fin m), F (Perm.decomposeFin.symm (w, τ)) -
          (m.factorial : ℝ) * μ w = 0 := by unfold μ; field_simp [hm_ne]; ring
      rw [hz, mul_zero, add_zero, mul_add]; congr 1; field_simp [hm_ne]
    calc (1 / ((m + 1).factorial : ℝ)) * ∑ w : Fin (m + 1), ∑ τ : Perm (Fin m),
            (F (Perm.decomposeFin.symm (w, τ)) - M) ^ 2
        = (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), ((1 / (m.factorial : ℝ)) *
            ∑ τ : Perm (Fin m), (F (Perm.decomposeFin.symm (w, τ)) - M) ^ 2) := by
          simp_rw [← mul_sum, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul,
            one_div_mul_one_div]
      _ = _ := by simp_rw [hsplit, sum_add_distrib, mul_add]
  change (1 / ((m + 1).factorial : ℝ)) * ∑ σ : Perm (Fin (m + 1)), (F σ - M) ^ 2 ≤
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1),
      ((1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
        (F (Perm.decomposeFin.symm (w, τ)) - μ w) ^ 2) + _
  rw [htot]
  suffices hbetween :
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), (μ w - M) ^ 2 ≤
      (1 / (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) *
        ∑ σ : Perm (Fin (m + 1)), ∑ j : Fin (m + 1),
          (F σ - F (σ * swap 0 j)) ^ 2 by linarith
  have hvar_pair :
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), (μ w - M) ^ 2 =
      (1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ∑ a : Fin (m + 1), ∑ w : Fin (m + 1), (μ a - μ w) ^ 2 := by
    have hsum : ∑ w : Fin (m + 1), μ w = ((m + 1 : ℕ) : ℝ) * M := by rw [hM]; field_simp [hm1_ne]
    have hL : (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), (μ w - M) ^ 2 =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), (μ w) ^ 2 - M ^ 2 := by
      have : ∀ w, (μ w - M) ^ 2 = (μ w) ^ 2 - (2 * M) * μ w + M ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
      field_simp [hm1_ne]; ring
    have hR : (1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) *
        ∑ a : Fin (m + 1), ∑ w : Fin (m + 1), (μ a - μ w) ^ 2 =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), (μ w) ^ 2 - M ^ 2 := by
      have : ∀ a w : Fin (m + 1), (μ a - μ w) ^ 2 = (μ a) ^ 2 + (μ w) ^ 2 - 2 * (μ a * μ w) :=
        fun _ _ => by ring
      simp_rw [this, sum_sub_distrib, sum_add_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← Finset.sum_mul, hsum]
      field_simp [hm1_ne]; ring
    rw [hL, hR]
  rw [hvar_pair]
  let C : Fin (m + 1) → Finset (Perm (Fin (m + 1))) := fun a =>
    Finset.univ.filter (fun σ => σ 0 = a)
  have hcoset_bij : ∀ a : Fin (m + 1),
      (∑ τ : Perm (Fin m), F (Perm.decomposeFin.symm (a, τ)) = ∑ σ ∈ C a, F σ) ∧
      (C a).card = m.factorial := by
    intro a
    have hsurj : ∀ σ ∈ C a, ∃ τ, ∃ (_ : τ ∈ (Finset.univ : Finset (Perm (Fin m)))),
        Perm.decomposeFin.symm (a, τ) = σ := by
      intro σ hσ
      refine ⟨(Perm.decomposeFin σ).2, mem_univ _, ?_⟩
      have h1 : (Perm.decomposeFin σ).1 = a := by
        have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin σ).1
          (Perm.decomposeFin σ).2
        rw [Equiv.symm_apply_apply] at this; exact this.symm.trans (mem_filter.mp hσ).2
      conv_rhs => rw [← Equiv.symm_apply_apply Perm.decomposeFin σ]
      exact congrArg Perm.decomposeFin.symm (Prod.ext h1.symm rfl)
    refine ⟨Finset.sum_bij (fun τ _ => Perm.decomposeFin.symm (a, τ))
      (fun τ _ => by simp [C, Perm.decomposeFin_symm_apply_zero])
      (fun _ _ _ _ h => congrArg Prod.snd (Perm.decomposeFin.symm.injective h)) hsurj
      (fun _ _ => rfl), ?_⟩
    have := card_bij (s := (Finset.univ : Finset (Perm (Fin m)))) (t := C a)
      (fun τ _ => Perm.decomposeFin.symm (a, τ))
      (fun τ _ => by simp [C, Perm.decomposeFin_symm_apply_zero])
      (fun _ _ _ _ h => congrArg Prod.snd (Perm.decomposeFin.symm.injective h)) hsurj
    rw [← this, card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpair_le : ∀ a w : Fin (m + 1),
      (μ a - μ w) ^ 2 ≤ (1 / (m.factorial : ℝ)) *
        ∑ σ ∈ C a, (F σ - F (σ * swap 0 (σ⁻¹ w))) ^ 2 := by
    intro a w
    have hμw : ∑ σ ∈ C w, F σ = ∑ σ ∈ C a, F (σ * swap 0 (σ⁻¹ w)) := by
      symm
      refine Finset.sum_bij (fun σ _ => σ * swap 0 (σ⁻¹ w))
        (fun σ _ => by
          simp only [C, mem_filter, mem_univ, true_and, Perm.coe_mul,
            Function.comp_apply, swap_apply_left, Perm.inv_def, Equiv.apply_symm_apply])
        (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
          have h01 : σ₁ 0 = a := (mem_filter.mp hσ₁).2
          have h02 : σ₂ 0 = a := (mem_filter.mp hσ₂).2
          have hi1 : (σ₁ * swap 0 (σ₁⁻¹ w))⁻¹ a = σ₁⁻¹ w := by
            simp [mul_inv_rev, ← h01, Perm.inv_def]
          have hi2 : (σ₂ * swap 0 (σ₂⁻¹ w))⁻¹ a = σ₂⁻¹ w := by
            simp [mul_inv_rev, ← h02, Perm.inv_def]
          have hsw : σ₁⁻¹ w = σ₂⁻¹ w := by rw [← hi1, heq, hi2]
          rw [hsw] at heq; exact mul_right_cancel heq)
        (fun τ hτ => by
          have h0 : τ 0 = w := (mem_filter.mp hτ).2
          refine ⟨τ * swap 0 (τ⁻¹ a), ?_, ?_⟩
          · simp only [C, mem_filter, mem_univ, true_and, Perm.coe_mul,
              Function.comp_apply, swap_apply_left, Perm.inv_def, Equiv.apply_symm_apply]
          · have hi : (τ * swap 0 (τ⁻¹ a))⁻¹ w = τ⁻¹ a := by
              simp [mul_inv_rev, ← h0, Perm.inv_def]
            rw [hi, mul_assoc, swap_mul_self, mul_one])
        (fun _ _ => rfl)
    have hμa : μ a = (1 / (m.factorial : ℝ)) * ∑ σ ∈ C a, F σ := by
      unfold μ; rw [(hcoset_bij a).1]
    have hμw' : μ w = (1 / (m.factorial : ℝ)) * ∑ σ ∈ C a, F (σ * swap 0 (σ⁻¹ w)) := by
      unfold μ; rw [(hcoset_bij w).1, hμw]
    rw [hμa, hμw', ← mul_sub, ← sum_sub_distrib, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := C a)
      (f := fun σ => F σ - F (σ * swap 0 (σ⁻¹ w)))
    rw [(hcoset_bij a).2] at hcs
    calc (1 / (m.factorial : ℝ)) ^ 2 * (∑ σ ∈ C a, (F σ - F (σ * swap 0 (σ⁻¹ w)))) ^ 2
        ≤ (1 / (m.factorial : ℝ)) ^ 2 *
            ((m.factorial : ℝ) * ∑ σ ∈ C a, (F σ - F (σ * swap 0 (σ⁻¹ w))) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by field_simp [hm_ne]
  calc (1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ∑ a : Fin (m + 1), ∑ w : Fin (m + 1), (μ a - μ w) ^ 2
      ≤ (1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ∑ a : Fin (m + 1), ∑ w : Fin (m + 1),
          ((1 / (m.factorial : ℝ)) * ∑ σ ∈ C a, (F σ - F (σ * swap 0 (σ⁻¹ w))) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w _ =>
          hpair_le a w) (by positivity)
    _ = (1 / (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) *
          ∑ a : Fin (m + 1), ∑ σ ∈ C a, ∑ w : Fin (m + 1),
            (F σ - F (σ * swap 0 (σ⁻¹ w))) ^ 2 := by
        simp_rw [← mul_sum]; rw [← mul_assoc]
        have hc : (1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * (1 / (m.factorial : ℝ)) =
            1 / (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hm1_ne, hm_ne]
        rw [hc]; congr 1; exact sum_congr rfl fun _ _ => sum_comm
    _ = (1 / (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) *
          ∑ σ : Perm (Fin (m + 1)), ∑ j : Fin (m + 1),
            (F σ - F (σ * swap 0 j)) ^ 2 := by
        congr 1
        rw [sum_fiberwise_of_maps_to (fun σ _ => mem_univ (σ 0))]
        exact sum_congr rfl fun σ _ => Fintype.sum_equiv σ⁻¹ _ _ fun _ => rfl

private lemma dirichlet_H_m_step {k m : ℕ} (hk : 2 ≤ k) (hmk : m + 1 ≤ k)
    (f : Perm (Fin k) → ℝ) :
    unifK k (fun π => f π * (f π - H_m k (m + 1) f π)) ≤
      unifK k (fun π => f π * (f π - H_m k m f π)) +
      ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * unifK k (fun π => f π * (f π - K_op k f π)) := by
  let V : (Fin m ↪ Fin k) → ℝ := fun ι' => unifK k fun π =>
    (1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m), (f (π * embedPerm ι' τ) - P_ι ι' f π) ^ 2
  let W : (Fin (m + 1) ↪ Fin k) → ℝ := fun ι => unifK k fun π =>
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ w : Fin (m + 1), ((1 / (m.factorial : ℝ)) *
      ∑ τ : Perm (Fin m), (f (π * embedPerm ι (Perm.decomposeFin.symm (w, τ))) -
        (1 / (m.factorial : ℝ)) * ∑ τ' : Perm (Fin m),
          f (π * embedPerm ι (Perm.decomposeFin.symm (w, τ')))) ^ 2)
  let D : (Fin (m + 1) ↪ Fin k) → ℝ := fun ι => unifK k fun π =>
    (1 / (2 * ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) *
      ∑ σ : Perm (Fin (m + 1)), ∑ j : Fin (m + 1),
        (f (π * embedPerm ι σ) - f (π * embedPerm ι (σ * swap 0 j))) ^ 2
  rw [dirichlet_H_m_eq_avg_var hmk]
  have havg :
      (1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) * ∑ ι : Fin (m + 1) ↪ Fin k,
        unifK k (fun π => (1 / ((m + 1).factorial : ℝ)) * ∑ σ : Perm (Fin (m + 1)),
          (f (π * embedPerm ι σ) - P_ι ι f π) ^ 2) ≤
      (1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) * ∑ ι, W ι +
      (1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) * ∑ ι, D ι := by
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ι _ => by
      dsimp only [W, D]; rw [← unifK_add]
      exact unifK_mono fun π => perm_var_step m (fun σ => f (π * embedPerm ι σ))) (by positivity)
  refine havg.trans (add_le_add ?_ ?_)
  · rw [dirichlet_H_m_eq_avg_var (by omega)]
    have hdm : ∀ (w : Fin (m + 1)) (τ : Perm (Fin m)),
        Perm.decomposeFin.symm (w, τ) =
          swap 0 w * Perm.decomposeFin.symm (0, τ) := fun w τ => by
      ext i; exact Fin.cases (by simp [Perm.decomposeFin_symm_apply_zero])
        (fun r => by simp [Perm.decomposeFin_symm_apply_succ]) i
    have hW : ∀ ι : Fin (m + 1) ↪ Fin k, W ι = V ((Fin.succEmb m).trans ι) := by
      intro ι; dsimp only [W, V]
      rw [unifK_smul, unifK_sum]
      have hw : ∀ w : Fin (m + 1),
          unifK k (fun π => (1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
            (f (π * embedPerm ι (Perm.decomposeFin.symm (w, τ))) -
              (1 / (m.factorial : ℝ)) * ∑ τ' : Perm (Fin m),
                f (π * embedPerm ι (Perm.decomposeFin.symm (w, τ')))) ^ 2) =
          V ((Fin.succEmb m).trans ι) := fun w => by
        have hrw : ∀ π τ, f (π * embedPerm ι (Perm.decomposeFin.symm (w, τ))) =
            f ((π * embedPerm ι (swap 0 w)) * embedPerm ((Fin.succEmb m).trans ι) τ) :=
          fun π τ => by rw [hdm, embedPerm_mul, embedPerm_liftSucc, mul_assoc]
        simp_rw [hrw]
        exact unifK_mul_right k (embedPerm ι (swap 0 w)) (fun π =>
          (1 / (m.factorial : ℝ)) * ∑ τ : Perm (Fin m),
            (f (π * embedPerm ((Fin.succEmb m).trans ι) τ) - P_ι ((Fin.succEmb m).trans ι) f π) ^ 2)
      simp_rw [hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, one_div_mul_cancel hm1, one_mul]
    simp_rw [hW]
    have hfib : ∑ ι : Fin (m + 1) ↪ Fin k, V ((Fin.succEmb m).trans ι) =
        ((k - m : ℕ) : ℝ) * ∑ ι' : Fin m ↪ Fin k, V ι' := by
      rw [← sum_fiberwise_of_maps_to
        (g := fun ι : Fin (m + 1) ↪ Fin k => (Fin.succEmb m).trans ι)
        (fun _ _ => mem_univ _), mul_sum]
      refine sum_congr rfl fun ι' _ => ?_
      rw [sum_congr rfl (fun ι hι => by rw [(mem_filter.mp hι).2]),
        sum_const, nsmul_eq_mul, card_emb_tail_fiber hmk ι']
    have hcard_rel : Fintype.card (Fin (m + 1) ↪ Fin k) =
        (k - m) * Fintype.card (Fin m ↪ Fin k) := by
      rw [← card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun ι : Fin (m + 1) ↪ Fin k => (Fin.succEmb m).trans ι)
        (fun _ _ => mem_univ _)]
      simp_rw [card_emb_tail_fiber hmk, sum_const, card_univ, smul_eq_mul, mul_comm]
    change (1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) * ∑ ι, V ((Fin.succEmb m).trans ι) ≤
      (1 / (Fintype.card (Fin m ↪ Fin k) : ℝ)) * ∑ ι', V ι'
    rw [hfib, hcard_rel, Nat.cast_mul]
    have hkm : ((k - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcm : (Fintype.card (Fin m ↪ Fin k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (card_fin_embedding_pos (by omega)))
    apply le_of_eq; field_simp [hkm, hcm]
  · rw [dirichlet_eq_half_sq_avg (by omega)]
    have hmf : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (card_fin_embedding_pos hmk))
    have hD_ι : ∀ ι : Fin (m + 1) ↪ Fin k, D ι =
        (1 / (2 * ((m + 1 : ℕ) : ℝ))) * ∑ j : Fin (m + 1),
          unifK k (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2) := by
      intro ι; dsimp only [D]
      rw [unifK_smul, unifK_sum]; simp_rw [unifK_sum]
      have hterm : ∀ (σ : Perm (Fin (m + 1))) (j : Fin (m + 1)),
          unifK k (fun π => (f (π * embedPerm ι σ) -
            f (π * embedPerm ι (σ * swap 0 j))) ^ 2) =
          unifK k (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2) := fun σ j => by
        simp_rw [embedPerm_mul, embedPerm_swap, ← mul_assoc]
        exact unifK_mul_right k (embedPerm ι σ) (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2)
      simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hmf, hm1]
    simp_rw [hD_ι]
    rw [← mul_sum, sum_comm]
    have hD_j : ∀ j : Fin (m + 1),
        (1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) * ∑ ι : Fin (m + 1) ↪ Fin k,
          unifK k (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2) =
        if j = 0 then 0 else
          (1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) * ∑ a : Fin k, ∑ b : Fin k,
            unifK k (fun π => (f π - f (π * swap a b)) ^ 2) := by
      intro j; split_ifs with hj
      · subst hj
        have hz : ∀ (ι : Fin (m + 1) ↪ Fin k) (π : Perm (Fin k)),
            (f π - f (π * swap (ι 0) (ι 0))) ^ 2 = 0 := fun ι π => by
          rw [swap_self, ← Perm.one_def, mul_one, sub_self, zero_pow (by norm_num)]
        simp_rw [hz]; simp [unifK]
      · let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)
        have hdiag0 : ∑ a : Fin k, ∑ b : Fin k,
            unifK k (fun π => (f π - f (π * swap a b)) ^ 2) =
            ∑ p ∈ pairs, unifK k (fun π => (f π - f (π * swap p.1 p.2)) ^ 2) := by
          rw [← Fintype.sum_prod_type
            (f := fun p : Fin k × Fin k => unifK k (fun π => (f π - f (π * swap p.1 p.2)) ^ 2))]
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => by
            simp only [pairs, mem_filter, mem_univ, true_and, not_not] at hnot
            have hz : ∀ π : Perm (Fin k),
                (f π - f (π * swap p.1 p.2)) ^ 2 = 0 := fun π => by
              rw [hnot, swap_self, ← Perm.one_def, mul_one, sub_self, zero_pow (by norm_num)]
            simp_rw [hz]; simp [unifK]
        rw [hdiag0, ← sum_fiberwise_of_maps_to
          (g := fun ι : Fin (m + 1) ↪ Fin k => (ι 0, ι j))
          (fun ι _ => show (ι 0, ι j) ∈ pairs from
            mem_filter.mpr ⟨mem_univ _, ι.injective.ne (Ne.symm hj)⟩),
          mul_sum, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have hconst : ∑ ι ∈ Finset.univ.filter (fun ι : Fin (m + 1) ↪ Fin k => (ι 0, ι j) = p),
            unifK k (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2) =
            ∑ _ι ∈ Finset.univ.filter (fun ι : Fin (m + 1) ↪ Fin k => ι 0 = p.1 ∧ ι j = p.2),
              unifK k (fun π => (f π - f (π * swap p.1 p.2)) ^ 2) :=
          sum_congr (by ext ι; simp [Prod.ext_iff]) fun ι hι => by
            have h1 : ι 0 = p.1 ∧ ι j = p.2 := (mem_filter.mp hι).2
            rw [h1.1, h1.2]
        rw [hconst, sum_const, nsmul_eq_mul]
        have hfib_cast : (((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
            (fun ι => ι 0 = p.1 ∧ ι j = p.2)).card : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) =
            (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ) := by
          exact_mod_cast card_emb_pair_fiber hmk j hj p.1 p.2 (mem_filter.mp hp).2
        have hfib_ne : (((Finset.univ : Finset (Fin (m + 1) ↪ Fin k)).filter
            (fun ι => ι 0 = p.1 ∧ ι j = p.2)).card : ℝ) ≠ 0 :=
          left_ne_zero_of_mul (hfib_cast.symm ▸ hc0)
        rw [← hfib_cast]; field_simp [hfib_ne, hc0, hk0, hk1]
    have hpull : (1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) *
        ((1 / (2 * ((m + 1 : ℕ) : ℝ))) * ∑ j : Fin (m + 1), ∑ ι : Fin (m + 1) ↪ Fin k,
          unifK k (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2)) =
        (1 / (2 * ((m + 1 : ℕ) : ℝ))) * ∑ j : Fin (m + 1),
          ((1 / (Fintype.card (Fin (m + 1) ↪ Fin k) : ℝ)) * ∑ ι : Fin (m + 1) ↪ Fin k,
            unifK k (fun π => (f π - f (π * swap (ι 0) (ι j))) ^ 2)) := by
      simp_rw [← mul_sum]; ring
    rw [hpull]
    simp_rw [hD_j]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, zero_add, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hD_eq : ∑ a : Fin k, ∑ b : Fin k,
        unifK k (fun π => (f π - f (π * swap a b)) ^ 2) =
        ((k : ℝ) ^ 2) * unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
          ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2) := by
      rw [unifK_smul, unifK_sum]; simp_rw [unifK_sum]; field_simp [hk0]
    rw [hD_eq]
    have hnn : 0 ≤ unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
        ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2) :=
      unifK_nonneg fun _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hfrac : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast Nat.le_succ m
    have hcoef_le : (1 / (2 * ((m + 1 : ℕ) : ℝ))) *
        ((m : ℝ) * ((1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2))) ≤
        ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) := by
      have hs : (1 / (2 * ((m + 1 : ℕ) : ℝ))) *
          ((m : ℝ) * ((1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2))) =
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ)) := by
        field_simp [hk0, hk1, hm1]
      rw [hs]
      calc ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ))
          ≤ 1 * (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = _ := one_mul _
    calc (1 / (2 * ((m + 1 : ℕ) : ℝ))) * ((m : ℝ) * ((1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) *
          (((k : ℝ) ^ 2) * unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
            ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2))))
        = ((1 / (2 * ((m + 1 : ℕ) : ℝ))) *
            ((m : ℝ) * ((1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) * ((k : ℝ) ^ 2)))) *
          unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
            ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2) := by ring
      _ ≤ (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ)) *
          unifK k (fun π => (1 / ((k : ℝ) ^ 2)) *
            ∑ a : Fin k, ∑ b : Fin k, (f π - f (π * swap a b)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef_le hnn
      _ = _ := by ring

theorem H_m_dirichlet_le {k m : ℕ} (hk : 2 ≤ k) (_hm1 : 1 ≤ m) (hmk : m ≤ k)
    (f : Perm (Fin k) → ℝ) :
    0 ≤ unifK k (fun π => f π * (f π - H_m k m f π)) ∧
    unifK k (fun π => f π * (f π - H_m k m f π)) ≤
      2 * (m : ℝ) * unifK k (fun π => f π * (f π - K_op k f π)) := by
  refine ⟨H_m_dirichlet_nonneg hmk f, ?_⟩
  have hind : ∀ n : ℕ, n ≤ k →
      unifK k (fun π => f π * (f π - H_m k n f π)) ≤
        (n : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
          unifK k (fun π => f π * (f π - K_op k f π)) := by
    intro n; induction n with
    | zero =>
      intro _
      have hH0 : H_m k 0 f = f := by
        ext π; unfold H_m
        have h1 : ∀ ι : Fin 0 ↪ Fin k, ∀ ρ : Perm (Fin 0), embedPerm ι ρ = 1 :=
          fun ι ρ => by rw [Subsingleton.elim ρ 1, embedPerm_one]
        simp_rw [h1, mul_one, sum_const, card_univ, Fintype.card_perm,
          Fintype.card_fin, Nat.factorial_zero, nsmul_eq_mul, Nat.cast_one, mul_one]
        have hc : Fintype.card (Fin 0 ↪ Fin k) = 1 := Fintype.card_unique
        rw [hc]; simp
      simp [hH0, unifK]
    | succ n ih =>
      intro hnk
      have hstep := dirichlet_H_m_step hk hnk f
      have hprev := ih (by omega)
      have hcomb : (n : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            unifK k (fun π => f π * (f π - K_op k f π)) +
            ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * unifK k (fun π => f π * (f π - K_op k f π)) =
          ((n + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
            unifK k (fun π => f π * (f π - K_op k f π)) := by push_cast; ring
      linarith
  have hk_ratio : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
  have hd_nn := dirichlet_nonneg k f
  calc unifK k (fun π => f π * (f π - H_m k m f π))
      ≤ (m : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) *
          unifK k (fun π => f π * (f π - K_op k f π)) := hind m hmk
    _ ≤ (m : ℝ) * 2 * unifK k (fun π => f π * (f π - K_op k f π)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ratio (Nat.cast_nonneg m)) hd_nn
    _ = 2 * (m : ℝ) * unifK k (fun π => f π * (f π - K_op k f π)) := by ring

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
