import Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH.Integral

noncomputable section
namespace HcRanks

open Set
open scoped Classical

variable (p : ℕ) [Fact p.Prime] {h r : ℕ}
  (a : Fin h → Fin r → ℤ) (x : Fin h → ℝ)

def scale (r : ℕ) := (p : ℤ_[p]) • (LinearMap.id : E p r →ₗ[ℤ_[p]] E p r)

def P (t : T p x) := (L p a (k p x t.val)).map (scale p r)

def sel (A : Finset (Fin h)) (t : T p x) := {i | i ∈ A ∧ active p x t i}

def U (A : Finset (Fin h)) (t : T p x) :=
  P p a x t ⊔ Submodule.span ℤ_[p] (row p a (k p x t.val) '' sel p x A t)

def rank (A : Finset (Fin h)) (t : T p x) :=
  Nat.log p (Nat.card (Q (U p a x A t) (P p a x t)))

def weight (A : Finset (Fin h)) (t : T p x) := g p * t.val * (rank p a x A t : ℝ)

def raised (A : Finset (Fin h)) (t : T p x) (i : Fin h) :=
  if i ∈ sel p x A t then k p x t.val i + 1 else k p x t.val i

variable (A : Finset (Fin h)) (t : T p x)

omit [Fact p.Prime] in
theorem le_raised : k p x t.val ≤ raised p x A t := by
  intro i
  unfold raised
  split
  · exact Nat.le_succ _
  · exact le_rfl

theorem scale_inj : Function.Injective (scale p r) := by
  intro z w heq
  ext j
  have hj := congrFun heq j
  change (((p : ℤ_[p]) : ℚ_[p])) * z j = (((p : ℤ_[p]) : ℚ_[p])) * w j at hj
  rw [PadicInt.coe_natCast] at hj
  exact mul_left_cancel₀ (q_nonzero p) hj

theorem scale_row (i : Fin h) (hi : i ∈ sel p x A t) :
    scale p r (row p a (raised p x A t) i) = row p a (k p x t.val) i := by
  have hs := row_scale p a (raised p x A t) i 1
  rw [pow_one, pow_one, raised, ite_eq_left hi, pow_succ, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ (q_nonzero p), one_mul] at hs
  exact hs

theorem image_raised :
    (L p a (raised p x A t)).map (scale p r) = U p a x A t := by
  have hp : P p a x t ≤ U p a x A t := le_sup_left
  have hs : Submodule.span ℤ_[p] (row p a (k p x t.val) '' sel p x A t) ≤ U p a x A t :=
    le_sup_right
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (sup_le ?_ (Submodule.span_le.mpr ?_))
    · intro z hz
      exact hp (Submodule.mem_map_of_mem
        ((show Z p r ≤ L p a (k p x t.val) from le_sup_left) hz))
    · rintro _ ⟨i, rfl⟩
      change scale p r (row p a (raised p x A t) i) ∈ U p a x A t
      by_cases hi : i ∈ sel p x A t
      · rw [scale_row p a x A t i hi]
        exact hs (Submodule.subset_span ⟨i, hi, rfl⟩)
      · apply hp
        apply Submodule.mem_map_of_mem
        simpa only [row, raised, ite_eq_right hi] using row_mem p a (k p x t.val) i
  · refine sup_le (Submodule.map_mono (L_mono p a (le_raised p x A t)))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, row_mem p a (raised p x A t) i, scale_row p a x A t i hi⟩

theorem tower_rank :
    p ^ M p a (k p x t.val) * Nat.card (Q (U p a x A t) (P p a x t)) =
      p ^ M p a (raised p x A t) := by
  have he := card_tower p (D := Z p r) (B := L p a (k p x t.val)) le_sup_left
    (L_mono p a (le_raised p x A t))
  rw [card_L, card_L] at he
  rw [← image_raised, P, card_map p _ _ _ (scale_inj p)]
  exact he

theorem rank_increment :
    M p a (raised p x A t) = M p a (k p x t.val) + rank p a x A t := by
  have he := tower_rank p a x A t
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (dvd_of_mul_left_eq _ he)
  rw [hd, ← pow_add] at he
  rw [rank, hd, Nat.log_pow (prime_one p)]
  have hh := congrArg (Nat.log p) he.symm
  simpa only [Nat.log_pow (prime_one p)] using hh

theorem U_le : U p a x A t ≤ L p a (k p x t.val) := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact (L p a (k p x t.val)).smul_mem (p : ℤ_[p]) hz
  · rintro _ ⟨i, _, rfl⟩
    exact row_mem p a _ i

theorem coord (K G : Type) [Field K] [AddCommGroup G] [Module K G] [Finite G] :
    Nonempty (G ≃+ (Fin (Module.finrank K G) → K)) := by
  let b := Module.finBasis K G
  exact ⟨b.equivFun.toAddEquiv⟩

theorem elementary (G : Type) [AddCommGroup G] [Finite G] (hk : ∀ z : G, p • z = 0) :
    Nonempty (G ≃+ (Fin (Nat.log p (Nat.card G)) → ZMod p)) := by
  let modG : Module (ZMod p) G := AddCommGroup.zmodModule hk
  obtain ⟨e⟩ := coord (ZMod p) G
  have hc : Nat.card G = p ^ Module.finrank (ZMod p) G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [hc, Nat.log_pow (prime_one p)]
  exact ⟨e⟩

theorem rank_equiv :
    Nonempty (Q (U p a x A t) (P p a x t) ≃+ (Fin (rank p a x A t) → ZMod p)) := by
  have hf : Finite (Q (U p a x A t) (P p a x t)) := by
    apply Nat.finite_of_card_ne_zero
    intro hz
    have he := tower_rank p a x A t
    rw [hz, mul_zero] at he
    exact (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) he.symm
  apply elementary p
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨w.val, U_le p a x A t w.property, rfl⟩

section Symmetry

variable (σ : Equiv.Perm (Fin h)) (u : E p r ≃ₗ[ℚ_[p]] E p r)

theorem map_L (hz : ∀ z, u z ∈ Z p r ↔ z ∈ Z p r)
    (hv : ∀ i, u (v p a i) = v p a (σ i) ∨ u (v p a i) = -v p a (σ i))
    (b c : Fin h → ℕ) (hc : ∀ i, c (σ i) = b i) :
    M p a c = M p a b := by
  let f := (u.restrictScalars ℤ_[p]).toLinearMap
  have hZ : (Z p r).map f = Z p r := by
    apply le_antisymm
    · rintro _ ⟨z, h, rfl⟩
      exact (hz z).mpr h
    · intro z h
      obtain ⟨y, rfl⟩ := u.surjective z
      exact ⟨y, (hz y).mp h, rfl⟩
  have hr (i : Fin h) : f (row p a b i) = row p a c (σ i) ∨
      f (row p a b i) = -row p a c (σ i) := by
    change u (row p a b i) = _ ∨ u (row p a b i) = _
    simp only [row, map_smul, hc]
    rcases hv i with he | he
    · exact Or.inl (by rw [he])
    · exact Or.inr (by rw [he, smul_neg])
  have hl : (L p a b).map f = L p a c := by
    unfold L
    rw [Submodule.map_sup, hZ, Submodule.map_span]
    apply congrArg (Z p r ⊔ ·)
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have hm : row p a c (σ i) ∈ Submodule.span ℤ_[p] (range (row p a c)) :=
        Submodule.subset_span (mem_range_self _)
      rcases hr i with he | he
      · rwa [he]
      · rw [he]; exact Submodule.neg_mem _ hm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      have hm : f (row p a b i) ∈ Submodule.span ℤ_[p] (f '' range (row p a b)) :=
        Submodule.subset_span (mem_image_of_mem _ (mem_range_self i))
      rcases hr i with he | he
      · rwa [he] at hm
      · rw [he] at hm; exact (Submodule.neg_mem_iff _).mp hm
  have he := card_map p (L p a b) (Z p r) f u.injective
  rw [hl, hZ] at he
  unfold M
  rw [he]

theorem rank_symmetry (hz : ∀ z, u z ∈ Z p r ↔ z ∈ Z p r)
    (hv : ∀ i, x (σ i) = x i ∧
      (u (v p a i) = v p a (σ i) ∨ u (v p a i) = -v p a (σ i))) :
    rank p a x (A.image σ) t = rank p a x A t := by
  have hk (i : Fin h) : k p x t.val (σ i) = k p x t.val i := by
    simp only [k, (hv i).1]
  apply Nat.add_left_cancel (n := M p a (k p x t.val))
  rw [← rank_increment, ← rank_increment]
  apply map_L p a σ u hz (fun i => (hv i).2)
  intro i
  have hs : σ i ∈ sel p x (A.image σ) t ↔ i ∈ sel p x A t := by
    simp [sel, active, hk, (hv i).1, σ.injective.eq_iff]
  unfold raised
  by_cases hi : i ∈ sel p x A t
  · rw [ite_eq_left (hs.mpr hi), ite_eq_left hi, hk]
  · rw [ite_eq_right (mt hs.mp hi), ite_eq_right hi, hk]

end Symmetry
end HcRanks
