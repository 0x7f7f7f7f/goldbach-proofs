import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Serre

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {K : Type} [Field K]

private theorem no_negative_primitive [CharZero K] {L : Type} [LieRing L] [LieAlgebra K L]
    {h e f : L} (ht : h ≠ 0 → IsSl2Triple h e f) (m : ℤ) (hm : 0 < m) (v : L)
    (hv : ⁅h, v⁆ = (-(m : K)) • v) (hz : ⁅e, v⁆ = 0)
    (hnil : ∃ n : ℕ, (LieAlgebra.ad K L f ^ n) v = 0) : v = 0 := by
  by_contra hne
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  have hh : h ≠ 0 := by
    intro hzero
    rw [hzero, zero_lie] at hv
    exact (neg_ne_zero.mpr hm') ((smul_eq_zero_iff_left hne).mp hv.symm)
  have hprim : (ht hh).HasPrimitiveVectorWith v (-(m : K)) := ⟨hne, hv, hz⟩
  -- At the last nonzero vector the string formula forces the weight to be a natural number.
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (LieModule.toEnd K L L f ^ n) v = 0) (by simpa using hne) hnil
  have he := hprim.lie_e_pow_succ_toEnd_f n
  rw [hn', lie_zero, eq_comm, smul_eq_zero_iff_left hn, mul_eq_zero, sub_eq_zero] at he
  have hcast : -(m : K) = n := he.resolve_left (Nat.cast_add_one_ne_zero n)
  have hi : -m = (n : ℤ) := by exact_mod_cast hcast
  omega

theorem sx_locally_nilpotent (K : Type) [Field K] (d : Bool) (i : I) (v : V8 K) :
    ∃ n : ℕ, (LieAlgebra.ad K (V8 K) (SX K d i) ^ n) v = 0 := by
  -- The Engel subalgebra is closed under brackets by the iterated Leibniz identity.
  let A := LieSubalgebra.engel K (SX K d i)
  have pre (x : V8 K) (hx : ⁅SX K d i, x⁆ ∈ A) : x ∈ A := by
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff K _ _).mp hx
    refine (LieSubalgebra.mem_engel_iff K _ _).mpr ⟨n+1, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]
    exact hn
  have hh (j : I) : sh K j ∈ A := by
    apply pre
    rw [← lie_skew, sh_sx K d j i]
    exact A.neg_mem (A.smul_mem _ (LieSubalgebra.self_mem_engel K _))
  have hx (b : Bool) (j : I) : SX K b j ∈ A := by
    have h : b = d ∨ b = !d := by cases b <;> cases d <;> decide
    rcases h with rfl | rfl
    · apply pre
      apply pre
      rw [sx_serre]
      exact A.zero_mem
    · apply pre
      rw [sx_opp]
      split
      · exact A.smul_mem _ (hh i)
      · exact A.zero_mem
  apply (LieSubalgebra.mem_engel_iff K _ _).mp
  exact serre_induction K (fun x => x ∈ A) A.zero_mem
    (fun _ _ => A.add_mem) (fun t _ => A.smul_mem t) hh hx
    (fun j _ => A.lie_mem (hh j)) (fun b j _ => A.lie_mem (hx b j)) v

private theorem sx_triple (K : Type) [Field K] (d : Bool) (i : I)
    (hn : (eps (!d) : K) • sh K i ≠ 0) :
    IsSl2Triple ((eps (!d) : K) • sh K i) (SX K (!d) i) (SX K d i) := by
  refine ⟨hn, ?_, ?_, ?_⟩
  · simpa using sx_opp K (!d) i i
  · rw [smul_lie, sh_sx K (!d) i i, ip_self (rt_e i)]
    cases d <;> norm_num [eps, two_smul]
  · rw [smul_lie, sh_sx K d i i, ip_self (rt_e i)]
    cases d <;> norm_num [eps, two_smul]

theorem lowest_zero [CharZero K] (d : Bool) (i : I) (m : ℤ) (hm : 0 < m) (v : V8 K)
    (hv : ⁅sh K i, v⁆ = ((eps d * m : ℤ) : K) • v) (hz : ⁅SX K (!d) i, v⁆ = 0) : v = 0 := by
  refine no_negative_primitive (sx_triple K d i) m hm v ?_ hz (sx_locally_nilpotent K d i v)
  rw [smul_lie, hv]
  cases d <;> simp [eps]

end ACG
