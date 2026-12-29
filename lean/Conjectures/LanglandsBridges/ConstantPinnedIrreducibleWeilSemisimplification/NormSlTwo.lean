import Mathlib

noncomputable section
namespace PW

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

private theorem ladder (x y h : Module.End k V) (hxy : x*y-y*x = h)
    (hx : h*x-x*h = (2:k) • x) (n : ℕ) (v : V) :
    (x^(n+1)) (y v) = y ((x^(n+1)) v) +
      ((n:k)+1) • (h ((x^n) v) - (n:k) • (x^n) v) := by
  have he (w : V) : x (y w) = y (x w) + h w := by
    rw [← hxy, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    abel
  have hd (w : V) : x (h w) = h (x w) - (2:k) • x w := by
    have hh : h (x w) - x (h w) = (2:k) • x w :=
      congrArg (fun f : Module.End k V => f w) hx
    rw [← hh, sub_sub_cancel]
  induction n with
  | zero => simp [he]
  | succ n ih =>
    rw [pow_succ' x (n+1), mul_apply_eq_comp, ih, map_add, he, map_smul, map_sub,
      hd, map_smul, ← mul_apply_eq_comp x (x^n), ← pow_succ', mul_apply_eq_comp x (x^(n+1)),
      Nat.cast_succ]
    module

-- A highest vector of weight zero cannot be in the image of the raising
-- operator. Otherwise the ladder identity places it in every higher image.
private theorem no_zero_weight (x y h : Module.End k V) (hn : IsNilpotent x)
    (hxy : x*y-y*x = h) (hx : h*x-x*h = (2:k) • x) (c : V)
    (hc : x c = 0) (hh : h c = 0) (hr : c ∈ LinearMap.range x) : c = 0 := by
  have lift (m : ℕ) : c ∈ LinearMap.range (x^(m+1)) := by
    induction m with
    | zero => simpa using hr
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      have e := ladder x y h hxy hx (m+1) v
      have hv' : (x^(m+1+1)) v = 0 := by
        rw [pow_succ' x (m+1), mul_apply_eq_comp, hv, hc]
      rw [hv', map_zero, zero_add, hv, hh, zero_sub, smul_neg, smul_smul, ← neg_smul] at e
      have ha : ((↑(m+1 : ℕ) : k)+1) ≠ 0 := Nat.cast_add_one_ne_zero (m+1)
      have hb : (↑(m+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact ((LinearMap.range (x^(m+1+1))).smul_mem_iff
        (neg_ne_zero.mpr (mul_ne_zero ha hb))).mp ⟨y v, e⟩
  obtain ⟨m, hm⟩ := hn
  simpa [pow_succ, hm] using lift m

variable [FiniteDimensional k V]

private theorem highest_nat (x y h : Module.End k V)
    (hxy : x*y-y*x = h) (hx : h*x-x*h = (2:k) • x) (hy : h*y-y*h = -((2:k) • y))
    {μ : k} {c : V} (hc : c ≠ 0) (he : h c = μ • c) (hz : x c = 0) :
    ∃ m : ℕ, μ = (m:k) := by
  by_cases hh : h = 0
  · refine ⟨0, ?_⟩
    rw [hh, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hc] at he
    exact he.trans Nat.cast_zero.symm
  let _ : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  have ht : IsSl2Triple h x y := by
    refine ⟨hh, hxy, ?_, ?_⟩
    · simpa only [two_smul k, two_nsmul] using! hx
    · simpa only [two_smul k, two_nsmul] using! hy
  have hp : ht.HasPrimitiveVectorWith c μ := ⟨hc, he, hz⟩
  exact hp.exists_nat

private theorem sum_nat (s : Multiset k) (h : ∀ a ∈ s, ∃ m : ℕ, a = (m:k)) :
    ∃ m : ℕ, s.sum = (m:k) ∧ (m = 0 → ∀ a ∈ s, a = 0) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons a s ih =>
    obtain ⟨n, hn⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨m, hm, he⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    refine ⟨n+m, by rw [Multiset.sum_cons, hn, hm, Nat.cast_add], ?_⟩
    intro hz b hb
    obtain ⟨hn', hm'⟩ := Nat.add_eq_zero_iff.mp hz
    rcases Multiset.mem_cons.mp hb with rfl | h'
    · rw [hn, hn', Nat.cast_zero]
    · exact he hm' _ h'


variable [IsAlgClosed k]

omit [CharZero k] in
private theorem common_eigen (x h : Module.End k V) (C : Submodule k V)
    (hx : h*x-x*h = (2:k) • x) (hs : ∀ v ∈ C, h v ∈ C)
    (hr : ∃ c ∈ C, c ≠ 0 ∧ c ∈ LinearMap.range x) :
    ∃ (μ : k) (c : V), c ∈ C ∧ c ≠ 0 ∧ c ∈ LinearMap.range x ∧ h c = μ • c := by
  let D := C ⊓ LinearMap.range x
  have hn : D ≠ ⊥ := by
    obtain ⟨c, ha, hb, hc⟩ := hr
    exact fun e => hb ((Submodule.eq_bot_iff D).mp e c ⟨ha,hc⟩)
  have : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hd (v : V) (hv : v ∈ D) : h v ∈ D := by
    refine ⟨hs v hv.1, ?_⟩
    obtain ⟨w, hw⟩ := hv.2
    have eq : h (x w) - x (h w) = (2:k) • x w :=
      congrArg (fun f : Module.End k V => f w) hx
    exact ⟨(2:k) • w + h w, by rw [map_add, map_smul, ← hw, ← eq, sub_add_cancel]⟩
  let T : Module.End k D := h.restrict (fun v hv => hd v hv)
  obtain ⟨μ, hμ⟩ := T.exists_eigenvalue
  obtain ⟨c, hc⟩ := hμ.exists_hasEigenvector
  exact ⟨μ, c.val, c.property.1, fun e => hc.2 (Subtype.ext e),
    c.property.2, congrArg Subtype.val hc.apply_eq_smul⟩

theorem sl2_trace (x y h : Module.End k V) (C : Submodule k V) (hn : IsNilpotent x)
    (hxy : x*y-y*x = h) (hx : h*x-x*h = (2:k) • x) (hy : h*y-y*h = -((2:k) • y))
    (hc : ∀ v ∈ C, x v = 0) (hs : ∀ v ∈ C, h v ∈ C) :
    ∃ m : ℕ, LinearMap.trace k C (h.restrict (fun v hv => hs v hv)) = (m:k) ∧
      ((∃ c ∈ C, c ≠ 0 ∧ c ∈ LinearMap.range x) → 0 < m) := by
  let T : Module.End k C := h.restrict (fun v hv => hs v hv)
  have mem (μ : k) : μ ∈ T.charpoly.roots ↔ T.HasEigenvalue μ := by
    rw [Polynomial.mem_roots T.charpoly_monic.ne_zero, Module.End.hasEigenvalue_iff_isRoot_charpoly]
  have nat (μ : k) (hμ : μ ∈ T.charpoly.roots) : ∃ m : ℕ, μ = (m:k) := by
    obtain ⟨v, hv⟩ := ((mem μ).mp hμ).exists_hasEigenvector
    exact highest_nat x y h hxy hx hy (c := v.val) (fun e => hv.2 (Subtype.ext e))
      (congrArg Subtype.val hv.apply_eq_smul) (hc _ v.property)
  obtain ⟨m, hm, hz⟩ := sum_nat T.charpoly.roots nat
  refine ⟨m, (Module.End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits T.charpoly)).trans hm, ?_⟩
  intro hr
  apply Nat.pos_of_ne_zero
  intro he
  obtain ⟨μ, c, ha, hb, hh, hv⟩ := common_eigen x h C hx hs hr
  have hμ : T.HasEigenvalue μ := by
    refine Module.End.hasEigenvalue_iff.mpr ?_
    intro hf
    have hp : (⟨c,ha⟩ : C) ∈ T.eigenspace μ :=
      Module.End.mem_eigenspace_iff.mpr (Subtype.ext hv)
    exact hb (congrArg Subtype.val ((Submodule.eq_bot_iff _).mp hf _ hp))
  rw [hz he _ ((mem μ).mpr hμ), zero_smul] at hv
  exact hb (no_zero_weight x y h hn hxy hx c (hc c ha) hv hh)

end PW
