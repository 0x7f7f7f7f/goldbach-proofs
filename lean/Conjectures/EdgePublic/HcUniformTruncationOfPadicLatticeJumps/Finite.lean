import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Jump

private theorem finite_aux {p h : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module ℤ_[p] E] (Z : Submodule ℤ_[p] E) (w : Fin h → E) (k : Fin h → ℕ)
    (hw : ∀ i, (p : ℤ_[p]) ^ k i • w i ∈ Z) :
    let L := Z ⊔ Submodule.span ℤ_[p] (Set.range w)
    Finite (↥L ⧸ (Z.comap L.subtype)) := by
  intro L
  let F := ∀ i : Fin h, ZMod (p ^ k i)
  let g (u : F) : L := ⟨∑ i, ((u i).val : ℤ_[p]) • w i,
    Submodule.mem_sup_right (Submodule.mem_span_range_iff_exists_fun ℤ_[p] |>.mpr
      ⟨fun i => ((u i).val : ℤ_[p]), rfl⟩)⟩
  apply Finite.of_surjective (fun u : F => Submodule.Quotient.mk (g u) :
    F → ↥L ⧸ (Z.comap L.subtype))
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨z, hz, t, ht, he⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp ht
  let u : F := fun i => PadicInt.toZModPow (k i) (c i)
  refine ⟨u, ?_⟩
  symm
  apply (Submodule.Quotient.eq _).mpr
  change (x : E) - ∑ i, ((u i).val : ℤ_[p]) • w i ∈ Z
  rw [← he, add_sub_assoc, ← sum_sub_distrib]
  apply Z.add_mem hz
  apply Z.sum_mem
  intro i _
  have hd : (p : ℤ_[p]) ^ k i ∣ c i - ((u i).val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, ZMod.natCast_zmod_val]
    exact sub_self _
  obtain ⟨b, hb⟩ := hd
  rw [← sub_smul, hb, mul_comm, mul_smul]
  exact Z.smul_mem b (hw i)

theorem finiteStep : ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ),
    let v := fun i j => (a i j : ℚ_[p])
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let Q := fun (S T : Submodule ℤ_[p] E) => ↥S ⧸ (T.comap S.subtype)
    let L := fun k : Fin h → ℕ =>
      Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => ((p : ℚ_[p]) ^ k i)⁻¹ • v i)
    ∀ k : Fin h → ℕ, Finite (Q (L k) Z) ∧ L (fun i => k i - 1) = mul p (L k) ⊔ Z := by
  intro p hp h r a v E Z mul Q L k
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hv (i : Fin h) : v i ∈ Z := by
    refine (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mpr
      ⟨fun j => (a i j : ℤ_[p]), ?_⟩
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, v]
    exact mul_one (a i j : ℚ_[p])
  let w (i : Fin h) (n : ℕ) : E := ((p : ℚ_[p]) ^ n)⁻¹ • v i
  have w0 (i : Fin h) : w i 0 ∈ Z := by simpa [w] using hv i
  have ws (i : Fin h) (n : ℕ) : (p : ℤ_[p]) • w i (n + 1) = w i n := by
    change (p : ℚ_[p]) • (((p : ℚ_[p]) ^ (n + 1))⁻¹ • v i) = _
    rw [smul_smul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  constructor
  · apply finite_aux Z (fun i => w i (k i)) k
    intro i
    change (p : ℤ_[p]) ^ k i • w i (k i) ∈ Z
    generalize k i = n
    induction n with
    | zero => simpa using w0 i
    | succ n ih => rw [pow_succ, mul_smul, ws]; exact ih
  · let f := (p : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E)
    change Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => w i (k i - 1)) =
      (Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => w i (k i))).map f ⊔ Z
    rw [Submodule.map_sup, Submodule.map_span f (Set.range fun i => w i (k i))]
    apply le_antisymm
    · refine sup_le le_sup_right (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      change w i (k i - 1) ∈ _
      cases hn : k i with
      | zero => exact Submodule.mem_sup_right (w0 i)
      | succ n =>
        apply Submodule.mem_sup_left
        apply Submodule.mem_sup_right
        apply Submodule.subset_span
        exact ⟨w i (k i), ⟨i, rfl⟩, by rw [hn]; exact ws i n⟩
    · refine sup_le (sup_le ?_ (Submodule.span_le.mpr ?_)) le_sup_left
      · rintro _ ⟨x, hx, rfl⟩
        exact Submodule.mem_sup_left (Z.smul_mem (p : ℤ_[p]) hx)
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change (p : ℤ_[p]) • w i (k i) ∈ _
        cases hn : k i with
        | zero => exact Submodule.mem_sup_left (Z.smul_mem _ (w0 i))
        | succ n =>
          rw [ws]
          apply Submodule.mem_sup_right
          apply Submodule.subset_span
          exact ⟨i, by simp [hn]⟩

end Jump
