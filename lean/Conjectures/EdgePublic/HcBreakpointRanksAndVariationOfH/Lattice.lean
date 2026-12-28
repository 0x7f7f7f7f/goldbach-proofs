import Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH.Levels

noncomputable section
namespace HcRanks

open Set

variable (p : ℕ) [Fact p.Prime] {h r : ℕ}

abbrev E (r : ℕ) := Fin r → ℚ_[p]

abbrev Lat (r : ℕ) := Submodule ℤ_[p] (E p r)

def Z (r : ℕ) : Lat p r :=
  Submodule.span ℤ_[p] (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E p r))

abbrev Q {p : ℕ} [Fact p.Prime] (B D : Lat p r) := ↥B ⧸ (D.comap B.subtype)

theorem card_tower {D B C : Lat p r} (h₁ : D ≤ B) (h₂ : B ≤ C) :
    Nat.card (Q B D) * Nat.card (Q C B) = Nat.card (Q C D) :=
  AddSubgroup.relIndex_mul_relIndex D.toAddSubgroup B.toAddSubgroup C.toAddSubgroup h₁ h₂

theorem card_map (B D : Lat p r) (f : E p r →ₗ[ℤ_[p]] E p r)
    (hf : Function.Injective f) :
    Nat.card (Q (B.map f) (D.map f)) = Nat.card (Q B D) :=
  AddSubgroup.relIndex_map_map_of_injective (f := f.toAddMonoidHom)
    D.toAddSubgroup B.toAddSubgroup hf

def v (a : Fin h → Fin r → ℤ) (i : Fin h) : E p r := fun j => (a i j : ℚ_[p])

variable (a : Fin h → Fin r → ℤ)

def row (b : Fin h → ℕ) (i : Fin h) := ((p : ℚ_[p]) ^ b i)⁻¹ • v p a i

def L (b : Fin h → ℕ) := Z p r ⊔ Submodule.span ℤ_[p] (range (row p a b))

def M (b : Fin h → ℕ) := Nat.log p (Nat.card (Q (L p a b) (Z p r)))

def m (b : Fin h → ℕ) : ℝ := (M p a b : ℝ) - M p a (fun i => b i - 1)

theorem v_mem (i : Fin h) : v p a i ∈ Z p r := by
  apply (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mpr
  refine ⟨fun j => (a i j : ℤ_[p]), ?_⟩
  ext j
  simp [Finset.sum_apply, Pi.single_apply, v, Algebra.smul_def]

theorem q_nonzero : (p : ℚ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem row_scale (b : Fin h → ℕ) (i : Fin h) (n : ℕ) :
    (p : ℤ_[p])^n • row p a b i =
    ((p : ℚ_[p])^n * ((p : ℚ_[p])^b i)⁻¹) • v p a i := by
  ext j
  change (((p : ℤ_[p])^n : ℤ_[p]) : ℚ_[p]) * (((p : ℚ_[p])^b i)⁻¹ * v p a i j) =
    ((p : ℚ_[p])^n * ((p : ℚ_[p])^b i)⁻¹) * v p a i j
  rw [PadicInt.coe_pow, PadicInt.coe_natCast, mul_assoc]

theorem row_mem (b : Fin h → ℕ) (i : Fin h) : row p a b i ∈ L p a b :=
  (show Submodule.span ℤ_[p] (range (row p a b)) ≤ L p a b from le_sup_right)
    (Submodule.subset_span (mem_range_self i))

theorem L_mono : Monotone (L p a) := by
  intro b c hbc
  refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  have he : (p : ℤ_[p])^(c i - b i) • row p a c i = row p a b i := by
    rw [row_scale, row, pow_sub₀ _ (q_nonzero p) (hbc i)]
    congr 1
    rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (q_nonzero p)), one_mul]
  rw [← he]
  exact (L p a c).smul_mem _ (row_mem p a c i)

theorem L_zero : L p a 0 = Z p r := by
  apply sup_eq_left.mpr
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  simpa [row] using v_mem p a i

theorem row_killed (b : Fin h → ℕ) (B : ℕ) (hb : ∀ i, b i ≤ B) (i : Fin h) :
    (p : ℤ_[p])^B • row p a b i ∈ Z p r := by
  rw [row_scale, ← pow_sub₀ _ (q_nonzero p) (hb i)]
  have eq : (p : ℚ_[p])^(B - b i) • v p a i =
      (p : ℤ_[p])^(B - b i) • v p a i := by
    ext j
    simp [Algebra.smul_def]
  rw [eq]
  exact (Z p r).smul_mem _ (v_mem p a i)

theorem L_killed (b : Fin h → ℕ) (B : ℕ) (hb : ∀ i, b i ≤ B) {y : E p r}
    (hy : y ∈ L p a b) : (p : ℤ_[p])^B • y ∈ Z p r := by
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp hw
  rw [smul_add, Finset.smul_sum]
  refine (Z p r).add_mem ((Z p r).smul_mem _ hz) (Submodule.sum_mem _ fun i _ => ?_)
  rw [smul_comm]
  exact (Z p r).smul_mem _ (row_killed p a b B hb i)

theorem coeff_mod (B : ℕ) (c : ℤ_[p]) :
    (p : ℤ_[p])^B ∣ ((PadicInt.toZModPow B c).val : ℤ_[p]) - c := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

theorem card_bound (b : Fin h → ℕ) (B : ℕ) (hb : ∀ i, b i ≤ B) :
    Nat.card (Q (L p a b) (Z p r)) ≤ p ^ (B * h) ∧
    Finite (Q (L p a b) (Z p r)) := by
  let f : (Fin h → ZMod (p^B)) → Q (L p a b) (Z p r) :=
    fun c => Submodule.Quotient.mk (⟨∑ i, ((c i).val : ℤ_[p]) • row p a b i,
      Submodule.sum_mem _ fun i _ => (L p a b).smul_mem _ (row_mem p a b i)⟩ : L p a b)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz, u, hu, hw⟩ := Submodule.mem_sup.mp w.property
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp hu
    refine ⟨fun i => PadicInt.toZModPow B (c i), (Submodule.Quotient.eq _).mpr ?_⟩
    change (∑ i, ((PadicInt.toZModPow B (c i)).val : ℤ_[p]) • row p a b i) -
      w.val ∈ Z p r
    rw [← hw, add_comm z, ← sub_sub, ← Finset.sum_sub_distrib]
    refine (Z p r).sub_mem (Submodule.sum_mem _ fun i _ => ?_) hz
    rw [← sub_smul]
    obtain ⟨d, hd⟩ := coeff_mod p B (c i)
    rw [hd, mul_comm, mul_smul]
    exact (Z p r).smul_mem d (row_killed p a b B hb i)
  refine ⟨?_, Finite.of_surjective f hs⟩
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, pow_mul] using
    Nat.card_le_card_of_surjective f hs

theorem card_L (b : Fin h → ℕ) :
    Nat.card (Q (L p a b) (Z p r)) = p ^ M p a b := by
  let B := Finset.univ.sup b
  have hb : ∀ i, b i ≤ B := fun i => Finset.le_sup (Finset.mem_univ i)
  let :=  (card_bound p a b B hb).2
  have hg : IsAddPGroup p (Q (L p a b) (Z p r)) := by
    intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨B, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact L_killed p a b B hb w.property
  obtain ⟨n, hn⟩ := IsAddPGroup.iff_card.mp hg
  unfold M
  rw [hn, Nat.log_pow (prime_one p)]

theorem M_le (b : Fin h → ℕ) (B : ℕ) (hb : ∀ i, b i ≤ B) :
    M p a b ≤ B * h := by
  have hh := (card_bound p a b B hb).1
  rw [card_L] at hh
  exact (pow_le_pow_iff_right₀ (prime_one p)).mp hh

theorem M_mono : Monotone (M p a) := by
  intro b c hbc
  have he := card_tower p (D := Z p r) (B := L p a b) le_sup_left (L_mono p a hbc)
  rw [card_L, card_L] at he
  exact (pow_le_pow_iff_right₀ (prime_one p)).mp
    (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) ⟨_, he.symm⟩)

end HcRanks
