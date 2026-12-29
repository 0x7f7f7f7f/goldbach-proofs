import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup

private theorem nt_small (z : ℂ) (h : ∀ n : ℕ, ‖z^n - 1‖ < (1/2 : ℝ)) : z = 1 := by
  have hs (u : ℂ) (hu : ‖u - 1‖ < (1/2 : ℝ)) :
      (3/2 : ℝ) * ‖u - 1‖ ≤ ‖u^2 - 1‖ := by
    have ht := norm_sub_le (u + 1) (u - 1)
    rw [show u + 1 - (u - 1) = (2 : ℂ) by ring, Complex.norm_two] at ht
    have hb : (3/2 : ℝ) ≤ ‖u + 1‖ := by linarith
    rw [show u^2 - 1 = (u + 1) * (u - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hbound (n : ℕ) : (3/2 : ℝ)^n * ‖z - 1‖ ≤ ‖z^(2^n : ℕ) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (3/2 : ℝ), mul_assoc, pow_succ (2 : ℕ), pow_mul]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3/2)).trans
        (hs _ (h (2^n)))
  by_contra hne
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1/2 : ℝ) / ‖z - 1‖)
    (by norm_num : (1 : ℝ) < 3/2)
  exact (not_lt_of_ge (hbound n)) ((h (2^n)).trans ((div_lt_iff₀ hpos).mp hn))

private theorem nt_complex (C E : Type) [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    (χ : C →* E)
    (hnb : ∀ U : Set C, (IsOpen U → 1 ∈ U →
      ∃ H : Subgroup C, IsOpen (H : Set C) ∧ (H : Set C) ⊆ U))
    (hc : Continuous χ)
    (hi : ∃ ι : E →* ℂˣ, Function.Injective ι ∧ Continuous ι) :
    IsOpen (χ.ker : Set C) := by
  obtain ⟨ι, hinj, hι⟩ := hi
  let F := fun x : C => (ι (χ x) : ℂ)
  have hF : Continuous F := Units.continuous_val.comp (hι.comp hc)
  let U := {x : C | ‖F x - 1‖ < (1/2 : ℝ)}
  have hu : IsOpen U := isOpen_lt (hF.sub continuous_const).norm continuous_const
  have h1 : (1 : C) ∈ U := by
    change ‖F 1 - 1‖ < (1/2 : ℝ)
    norm_num [F]
  obtain ⟨H, hH, hsub⟩ := hnb U hu h1
  have hker : H ≤ χ.ker := by
    intro x hx
    change χ x = 1
    apply hinj
    rw [map_one]
    apply Units.ext
    change (ι (χ x) : ℂ) = 1
    apply nt_small
    intro n
    have ht := hsub (H.pow_mem hx n)
    change ‖(ι (χ (x^n)) : ℂ) - 1‖ < (1/2 : ℝ) at ht
    rw [map_pow, map_pow, Units.val_pow_eq_pow_val] at ht
    exact ht
  exact Subgroup.isOpen_mono hker hH

private theorem nt_padic (C E : Type) [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    (χ : C →* E) (hc : Continuous χ)
    (hi : ∃ (p l : ℕ) (V : ℕ → Subgroup E) (A B : Subgroup C),
      Nat.Prime p ∧ Nat.Prime l ∧ p ≠ l ∧
      (∀ n, IsOpen (V n : Set E)) ∧
      (∀ y, (∀ n, y ∈ V n) → y = 1) ∧
      (∀ n, ∃ b : ℕ, ∀ y ∈ V 0, y^(l^b) ∈ V n) ∧
      IsOpen (A : Set C) ∧ B ≤ χ.ker ∧
      ∀ H : Subgroup C, (IsOpen (H : Set C) →
        ∀ x ∈ A, ∃ r : ℕ, x^(p^r) ∈ H ⊔ B)) :
    IsOpen (χ.ker : Set C) := by
  obtain ⟨p, l, V, A, B, hp, hl, hne, ho, hsep, hV, ha, hb, hA⟩ := hi
  have hpre (n : ℕ) : IsOpen ((V n).comap χ : Set C) := (ho n).preimage hc
  have hsub : A ⊓ (V 0).comap χ ≤ χ.ker := by
    intro x hx
    apply χ.mem_ker.mpr
    apply hsep
    intro n
    obtain ⟨b, hpow⟩ := hV n
    have h₁ : χ x ^ (l^b) ∈ V n := hpow (χ x) hx.2
    obtain ⟨r, hr⟩ := hA ((V n).comap χ) (hpre n) x hx.1
    have hB : B ≤ (V n).comap χ := hb.trans (χ.ker_le_comap (V n))
    rw [sup_eq_left.mpr hB] at hr
    have h₂ : χ x ^ (p^r) ∈ V n := by
      rw [← map_pow]
      exact hr
    have hgcd : Nat.gcd (p^r) (l^b) = 1 := Nat.coprime_pow_primes r b hp hl hne
    have ht : χ x ^ (Nat.gcd (p^r) (l^b) : ℤ) ∈ V n := by
      rw [Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      exact (V n).mul_mem ((V n).zpow_mem h₂ _) ((V n).zpow_mem h₁ _)
    rwa [hgcd, zpow_natCast, pow_one] at ht
  exact Subgroup.isOpen_mono hsub (ha.inter (hpre 0))

private theorem nt_finite (C E : Type) [CommGroup C] [CommGroup E]
    (d : C →* Multiplicative ℤ) (χ : C →* E)
    (hf : (χ '' (d.ker : Set C)).Finite)
    (hsq : ∀ x, χ x ^ 2 ∈ χ '' (d.ker : Set C)) :
    (Set.range χ).Finite ∧ ∃ m : ℕ, 0 < m ∧ (∀ x ∈ d.ker, χ x ^ m = 1) ∧
      ∀ x, χ x ^ (2*m) = 1 := by
  let H := d.ker.map χ
  have hH : (H : Set E).Finite := hf
  letI : Finite ↥H := hH.to_subtype
  let m := Nat.card ↥H
  have hm : 0 < m := Nat.card_pos
  have hp (y : E) (hy : y ∈ H) : y ^ m = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hy)
  have hp2 (x : C) : χ x ^ (2*m) = 1 := by
    rw [pow_mul]
    exact hp _ (hsq x)
  refine ⟨?_, m, hm, fun x hx => hp _ (Subgroup.mem_map_of_mem χ hx), hp2⟩
  obtain ⟨b, hb⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq d.range).mp inferInstance
  have hbr : b ∈ d.range := by
    rw [← hb]
    exact Subgroup.mem_zpowers b
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hbr
  subst b
  have ho : IsOfFinOrder (χ a) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2*m, Nat.mul_pos (by decide) hm, hp2 a⟩
  have hz : (Subgroup.zpowers (χ a) : Set E).Finite := by
    rw [← ho.powers_eq_zpowers]
    exact ho.finite_powers
  letI : Finite ↥(Subgroup.zpowers (χ a)) := hz.to_subtype
  let f : ↥H × ↥(Subgroup.zpowers (χ a)) → E := fun p => p.1.val * p.2.val
  apply (Set.finite_range f).subset
  rintro _ ⟨x, rfl⟩
  have hx : d x ∈ Subgroup.zpowers (d a) := by
    rw [hb]
    exact MonoidHom.mem_range.mpr ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hk : x / a ^ n ∈ d.ker := by
    rw [MonoidHom.mem_ker, map_div, map_zpow, hn]
    simp
  refine ⟨(⟨χ (x / a ^ n), Subgroup.mem_map_of_mem χ hk⟩,
    ⟨χ a ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩), ?_⟩
  change χ (x / a ^ n) * χ a ^ n = χ x
  rw [map_div, map_zpow, div_mul_cancel]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V27Part3NormTrivialIdeleCharacters : (by
  classical
  exact
    ∀ (C E : Type) [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
      [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
      (s : C ≃* C) (d : C →* Multiplicative ℤ) (χ : C →* E),
      Function.Involutive s → (∀ x, d (s x) = d x) →
      IsCompact (d.ker : Set C) →
      (∀ U : Set C, (IsOpen U → 1 ∈ U →
        ∃ H : Subgroup C, IsOpen (H : Set C) ∧ (H : Set C) ⊆ U)) →
      Continuous χ → (∀ x, χ (x * s x) = 1) →
      ((∃ ι : E →* ℂˣ, Function.Injective ι ∧ Continuous ι) ∨
        (∃ (p l : ℕ) (V : ℕ → Subgroup E) (A B : Subgroup C),
          Nat.Prime p ∧ Nat.Prime l ∧ p ≠ l ∧
          (∀ n, IsOpen (V n : Set E)) ∧
          (∀ y, (∀ n, y ∈ V n) → y = 1) ∧
          (∀ n, ∃ b : ℕ, ∀ y ∈ V 0, y^(l^b) ∈ V n) ∧
          IsOpen (A : Set C) ∧ B ≤ χ.ker ∧
          ∀ H : Subgroup C, (IsOpen (H : Set C) →
            ∀ x ∈ A, ∃ r : ℕ, x^(p^r) ∈ H ⊔ B))) →
      IsOpen (χ.ker : Set C) ∧
        (χ '' (d.ker : Set C)).Finite ∧
        (∀ x, χ x ^ 2 ∈ χ '' (d.ker : Set C)) ∧
        (Set.range χ).Finite ∧
        ∃ m : ℕ, 0 < m ∧ (∀ x ∈ d.ker, χ x ^ m = 1) ∧
          ∀ x, χ x ^ (2*m) = 1) := by
  classical
  intro C E _ _ _ _ _ _ s d χ _ hd hcomp hnb hc hn hi
  have ho : IsOpen (χ.ker : Set C) := by
    rcases hi with hi | hi
    · exact nt_complex C E χ hnb hc hi
    · exact nt_padic C E χ hc hi
  have hf : (χ '' (d.ker : Set C)).Finite := by
    let U := fun y : C => (fun x : C => x / y) ⁻¹' (χ.ker : Set C)
    have hU (y : C) : IsOpen (U y) :=
      by
        have hy : Continuous (fun x : C => x / y) := by
          simp only [div_eq_mul_inv]
          exact continuous_id.mul continuous_const
        exact ho.preimage hy
    have hu : (d.ker : Set C) ⊆ ⋃ i, U i := by
      intro x _
      apply Set.mem_iUnion.mpr
      refine ⟨x,?_⟩
      change χ (x/x) = 1
      rw [div_eq_mul_inv,mul_inv_cancel, map_one]
    obtain ⟨t,ht⟩ := hcomp.elim_finite_subcover U hU hu
    apply (t.finite_toSet.image χ).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    change χ (x / y) = 1 at hxy
    rw [map_div,div_eq_one] at hxy
    exact ⟨y,hy,hxy.symm⟩
  have hsq (x : C) : χ x ^ 2 ∈ χ '' (d.ker : Set C) := by
    refine ⟨x / s x,?_,?_⟩
    · change d (x / s x) = 1
      rw [map_div,hd,div_eq_mul_inv,mul_inv_cancel]
    · have h := hn x
      rw [map_mul] at h
      have hi : χ (s x) = (χ x)⁻¹ := by
        apply mul_left_cancel (a := χ x)
        rw [h,mul_inv_cancel]
      rw [map_div,hi,div_inv_eq_mul,pow_two]
  exact ⟨ho,hf,hsq,nt_finite C E d χ hf hsq⟩
