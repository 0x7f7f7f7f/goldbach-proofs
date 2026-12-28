import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Jump

private theorem pow_move {p : ℕ} [Fact p.Prime] {r : ℕ}
    (n : ℕ) (x : Fin r → ℚ_[p]) :
    (p : ℤ_[p]) ^ n • x = (p : ℚ_[p]) ^ n • x := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

private theorem inv_down {p : ℕ} [Fact p.Prime] {r : ℕ}
    {S : Submodule ℤ_[p] (Fin r → ℚ_[p])} {v : Fin r → ℚ_[p]}
    {n m : ℕ} (hm : m ≤ n) (hv : ((p : ℚ_[p]) ^ n)⁻¹ • v ∈ S) :
    ((p : ℚ_[p]) ^ m)⁻¹ • v ∈ S := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h := S.smul_mem ((p : ℤ_[p]) ^ u) hv
  rw [pow_move, pow_add, mul_inv_rev, mul_smul, smul_inv_smul₀ (pow_ne_zero u hp)] at h
  exact h

private theorem inv_span {p : ℕ} [Fact p.Prime] {r : ℕ}
    {S : Submodule ℤ_[p] (Fin r → ℚ_[p])} {s : Set (Fin r → ℚ_[p])}
    (n : ℕ) (h : ∀ x ∈ s, ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ S)
    (y : Fin r → ℚ_[p]) (hy : (p : ℚ_[p]) ^ n • y ∈ Submodule.span ℤ_[p] s) :
    y ∈ S := by
  have aux : ∀ z ∈ Submodule.span ℤ_[p] s, ((p : ℚ_[p]) ^ n)⁻¹ • z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [smul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact S.smul_mem a hx
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using aux _ hy

private theorem row_integral {p : ℕ} [Fact p.Prime] {r : ℕ}
    (a : Fin r → ℤ) :
    (fun j => (a j : ℚ_[p])) ∈ Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : Fin r → ℚ_[p])) := by
  have eq : (fun j => (a j : ℚ_[p])) =
      ∑ i, a i • (Pi.single i (1 : ℚ_[p]) : Fin r → ℚ_[p]) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ (a i) (Submodule.subset_span (Set.mem_range_self i))

theorem truncate : ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ) (D : ℕ),
    let v := fun i j => (a i j : ℚ_[p])
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let L := fun k : Fin h → ℕ =>
      Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => ((p : ℚ_[p]) ^ k i)⁻¹ • v i)
    let K := (h+1)*(D+1)+1
    (∀ i, a i ≠ 0) →
    ∀ k : Fin h → ℕ,
    let cut := fun i => min (k i) K
    let P := mul p (L k)
    let High := fun b : ℕ => {i | b+D+1 < k i}
    (∃ b : ℕ, b + D + 1 < K ∧ (∀ i, k i ≤ b ∨ b + D + 1 < k i) ∧
      (∀ i ∈ High b, b+D+2 ≤ cut i) ∧
      (∃ B : Set (Fin h), B ⊆ High b ∧ LinearIndependent ℚ_[p] (fun i : B => v i) ∧
        Submodule.span ℚ_[p] (v '' B) = Submodule.span ℚ_[p] (v '' High b) ∧
        ∀ x ∈ Submodule.span ℚ_[p] (v '' High b),
          (p : ℚ_[p]) ^ b • x ∈ Z →
          (p : ℚ_[p]) ^ (b+D) • x ∈ Submodule.span ℤ_[p] (v '' B))) →
    Z ⊓ P = Z ⊓ mul p (L cut) := by
  intro p hp h r a D v E Z mul L K _ k cut P High hex
  obtain ⟨b, hb, hgap, hcut, B, hB, _, _, hsat⟩ := hex
  have hne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hZ : Z ≤ L cut := le_sup_left
  have gen (t : Fin h → ℕ) (i : Fin h) :
      ((p : ℚ_[p]) ^ t i)⁻¹ • v i ∈ L t :=
    (show Submodule.span ℤ_[p] (Set.range fun j => ((p : ℚ_[p]) ^ t j)⁻¹ • v j)
      ≤ L t from le_sup_right) (Submodule.subset_span (Set.mem_range_self i))
  apply le_antisymm
  · let W := Submodule.span ℚ_[p] (v '' High b)
    let T := Z.comap ((p : ℤ_[p]) ^ b • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    have hsplit : L k ≤ (L cut ⊓ T) ⊔ W.restrictScalars ℤ_[p] := by
      apply sup_le
      · apply le_sup_of_le_left
        exact le_inf hZ (fun x hx => Z.smul_mem _ hx)
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        rcases hgap i with hlo | hhi
        · apply (show L cut ⊓ T ≤ (L cut ⊓ T) ⊔ W.restrictScalars ℤ_[p] from le_sup_left)
          have hi : cut i = k i := min_eq_left (by omega)
          have hgen := gen cut i
          rw [hi] at hgen
          refine ⟨hgen, ?_⟩
          change (p : ℤ_[p]) ^ b • (((p : ℚ_[p]) ^ k i)⁻¹ • v i) ∈ Z
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hlo
          rw [pow_move, hu, Nat.add_comm (k i), pow_add, mul_smul,
            smul_inv_smul₀ (pow_ne_zero _ hne), ← pow_move]
          exact Z.smul_mem _ (row_integral (a i))
        · apply (show W.restrictScalars ℤ_[p] ≤ (L cut ⊓ T) ⊔ W.restrictScalars ℤ_[p] from
            le_sup_right)
          exact W.smul_mem _ (Submodule.subset_span ⟨i, hhi, rfl⟩)
    have hbase : ∀ z ∈ v '' B, ((p : ℚ_[p]) ^ (b+D))⁻¹ • z ∈ mul p (L cut) := by
      rintro _ ⟨i, hi, rfl⟩
      have hj := hcut i (hB hi)
      apply Submodule.mem_map.mpr
      refine ⟨((p : ℚ_[p]) ^ (b+D+1))⁻¹ • v i, inv_down (by omega) (gen cut i), ?_⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ_[p], pow_succ, mul_inv_rev, mul_smul,
        smul_inv_smul₀ hne]
    intro x hx
    obtain ⟨hxZ, hxp⟩ := Submodule.mem_inf.mp hx
    obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hxp
    obtain ⟨l, hl, w, hw, rfl⟩ := Submodule.mem_sup.mp (hsplit hy)
    change (p : ℤ_[p]) • (l + w) = x at heq
    rw [smul_add] at heq
    refine ⟨hxZ, ?_⟩
    rw [← heq]
    apply Submodule.add_mem
    · exact Submodule.mem_map.mpr ⟨l, hl.1, rfl⟩
    · apply inv_span (b+D) hbase
      apply hsat
      · exact W.smul_of_tower_mem _ hw
      · have hlZ : (p : ℤ_[p]) ^ b • l ∈ Z := hl.2
        rw [← pow_move, show (p : ℤ_[p]) • w = x - (p : ℤ_[p]) • l from
          eq_sub_of_add_eq' heq, smul_sub, smul_comm _ (p : ℤ_[p]) l]
        exact Z.sub_mem (Z.smul_mem _ hxZ) (Z.smul_mem _ hlZ)
  · apply inf_le_inf_left
    apply Submodule.map_mono
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact inv_down (min_le_left (k i) K) (gen k i)

end Jump
